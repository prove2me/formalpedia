-- Prove2me | Theorems.hex_a7.hex_7a.Thm_Flattening_Toy_toyAs_complete
-- name    : Flattening.Toy.toyAs_complete
-- status  : Proved
-- author  : @zangetsu
-- created : 2026-12-18T01:39:19.126488+00:00
-- url     : https://prove2.me/theorems/a77abaf7-993c-5191-86bf-d643a188e3b6
-- title:
--   The toy answer list is complete
-- statement:
--   Every boolean answer occurs in the toy answer list:
--
--   $$\forall a : \mathrm{Bool},\ a \in \mathrm{toyAs}.$$
--
--   A completeness check for the finite toy used in the flattening envelope examples.
-- source:
--   PvNP-Lean (LeanReceipts project), lean/Flattening.lean lines 603-606, https://github.com/IsaiahN/PvNP-Lean/blob/cc093e1acdc0346a92866878f49a9414ba345157/lean/Flattening.lean#L603-L606; programme record Run 1495; summary paper v11, doi:10.5281/zenodo.25345243

import Mathlib.Tactic
import Definitions.hex_5d.hex_08.Def_Flattening

/-!
# Flattening - THE FLATTENING LEMMA: POLY ENVELOPE + POLY PATH COUNT => ADAPTIVITY IS NOT LOAD-BEARING

THE ONE QUESTION: when is a reduction's ADAPTIVITY load-bearing? The answer this
file kernel-checks: if the query ENVELOPE is small (polynomial) and the number of
answer PATHS is small (polynomial), then there is a NONADAPTIVE reduction with
the SAME OUTPUT on every path - the adaptive schedule can be flattened, and the
flattening asks at most one query per reachable history.

THE FIGURES (the corridor's voice): the adaptive-schedule room at Run 1475 wrote
a concrete schedule and REFUSED it by this lemma. The refusal is the point: a
schedule that asks its next query only after seeing an answer is a tree of
answer paths; if the tree is small and every query ever asked lies in a small
envelope, then asking the WHOLE envelope up front - nonadaptively - and
replaying the adaptive run offline on the recorded answers reproduces the
adaptive output EXACTLY. The adaptivity bought nothing the envelope did not
already pay for.

WHAT THIS FILE IS: a fully finite, self-contained toy model in the corridor's
style (`TwoCurrencies`, `HillAssemblySpec`): every run is a decidable recursion
with explicit fuel, the main theorems hold for ARBITRARY types `Q A B` with an
explicit finite answer alphabet `as : List A`, and the toy facts are closed by
`decide`.

THE ENVELOPE IS A LIST, NOT A SET (no `eraseDups`): `envelopeL` records every
query asked along every reachable history, WITH REPETITION. That is the honest
object a flattening schedule asks, and its length is the query count the lemma
bounds; the number of DISTINCT queries is at most that length. Nothing is
deduplicated.

WHAT IS PROVED (exactly what the file contains).
- THE MODEL: an oracle `O : Q → A`; an adaptive strategy (`next : List A →
  Option Q` reads the answer history, `out : List A → B` reads the final one);
  the adaptive RUN by recursion (with fuel); its OUTPUT.
- THE REPLAY: `replay` runs the strategy against a PARTIAL answer table
  `Q → Option A`, stuck exactly when the table does not know the next query.
  `replay_full`: against the full table `fun q => some (O q)` the replay IS the
  adaptive run - every history, every fuel. This needs no envelope at all.
- THE ENVELOPE AND THE PATH COUNT: `pathsL as i` is the list of answer
  histories of exactly `i` steps over the answer alphabet `as`; `treeL as n` is
  every reachable history of `≤ n` steps (THE PATH COUNT is its length, and it
  is duplicate-free - `treeL_nodup`); `envelopeL as n` is every query asked from
  a reachable history (THE ENVELOPE). Every history at depth `i` has length `i`;
  extending a reachable history along an asked query stays reachable.
- THE FLATTENING THEOREM: for every oracle `O`, if a fixed query list `L` covers
  the envelope then the flattened run - ask `L` nonadaptively, replay offline -
  returns `some` of the adaptive output (`flattening_of_covers`); in particular
  with `L` the envelope itself (`flattening`). The query list is a function of
  `L` alone, never of the oracle's answers (`queryPhase_nonadaptive`).
- THE ARITHMETIC: the flattened query count is `|envelopeL|`; it is at most the
  path count `|treeL|` (one query per history), which is at most the path count
  times the per-path query bound `n + 1`, and at most `sum_{i ≤ n} |as|^i`.
- THE TOY: `Q = Fin 3`, `A = Bool`, a three-query strategy whose envelope is
  `[0, 1, 2]` and whose tree has seven distinct histories; the adaptive and
  flattened runs are exhibited for two oracles and the equality checked by
  `decide`.

WHAT IS NOT PROVED (named, never claimed): nothing here is asymptotic, nothing
here is a claim about a real reduction, a machine model, or P vs NP. The real
lemma speaks of a POLYNOMIAL envelope and a POLYNOMIAL path count as functions
of an input length; here both are literally finite lists at a fixed fuel `n`,
and the "polynomial" reading is the arithmetic of Section 4, not a complexity
class. The real reduction queries an infinite oracle; here the answer alphabet
is the finite list `as` (assumed to cover `A`). The proof SHAPE - replay on
recorded answers, no classical choice - is what is certified.

THE HONEST SCOPE: the flattening is an identity of OUTPUTS, not of costs; the
flattened schedule asks every envelope query even on the paths that needed two.
That is the price the lemma names, and it is bounded by the path count times the
per-path bound. Circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

open Flattening

/-! ### 0. THE MODEL: ORACLES, ADAPTIVE STRATEGIES, RUNS -/

variable {Q A B : Type}















/-! ### 1. THE NONADAPTIVE QUERY PHASE AND THE FLATTENED RUN

The flattened reduction has two halves: a NONADAPTIVE query phase (ask every
query of a fixed list, in order, record the answers) and the offline replay.
The query list is the input - no answer ever influences a later query. -/

variable [DecidableEq Q]













/-! ### 2. THE ANSWER TREE AND THE ENVELOPE

`as : List A` is the answer alphabet (a finite list covering `A`). `pathsL as i`:
the answer histories of exactly `i` steps. `treeL as n`: every reachable history
of at most `n` steps - its length is THE PATH COUNT. `envelopeL as n`: every
query asked from a history in the tree - THE ENVELOPE, with repetition. -/

































/-! ### 3. THE FLATTENING THEOREM -/









/-! ### 4. THE PATH-COUNT / ENVELOPE ARITHMETIC

The flattened query count is `|envelopeL|`. The envelope is at most the tree (one
query per history), the tree is at most the path count times the per-path bound
`n + 1`, and at most the geometric sum `sum_{i ≤ n} |as|^i`. -/























/-! ### 4b. THE PATH COUNT IS A COUNT: `treeL` is duplicate-free -/















/-! ### 5. THE TOY: `Q = Fin 3`, `A = Bool`, an adaptive strategy whose envelope
is `[0, 1, 2]` and whose tree has seven distinct histories - the adaptive and
flattened runs exhibited, the equality checked by `decide`. -/

open Toy

theorem Flattening.Toy.toyAs_complete : ∀ a : Bool, a ∈ toyAs := by sorry
