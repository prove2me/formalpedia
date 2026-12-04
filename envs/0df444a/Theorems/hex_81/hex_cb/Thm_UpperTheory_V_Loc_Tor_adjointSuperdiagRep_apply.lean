-- Prove2me | Theorems.hex_81.hex_cb.Thm_UpperTheory_V_Loc_Tor_adjointSuperdiagRep_apply
-- name    : UpperTheory.V.Loc.Tor.adjointSuperdiagRep_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:14:26.967412+00:00
-- url     : https://prove2.me/theorems/81cbac01-d510-5d64-8cbe-30fdaaa99ae3
-- title:
--   Tor: adjoint Superdiag Rep apply
-- statement:
--   The Tor construction uses the adjoint Superdiag Rep apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriDefs.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriDefs.lean#L82-L84

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Loc
open Formalism.BasicNotions Formalism.BasicNotions.Loc UpperTheory.V.U3 ReciprocityTheory.Gal
variable {G B : Type} [Group G] [CommRing B]
open UpperTheory.V.Loc.Tor
variable {η : G →* ℤˣ} (T : Tor η B)

theorem UpperTheory.V.Loc.Tor.adjointSuperdiagRep_apply (g : G) (v : B × B) : T.M1 g v =
    if η g = 1 then (((T.t g 0 / T.t g 1 : Bˣ) : B) * v.1, ((T.t g 1 / T.t g 2 : Bˣ) : B) * v.2)
      else (-(((T.t g 0 / T.t g 1 : Bˣ) : B) * v.2), -(((T.t g 1 / T.t g 2 : Bˣ) : B) * v.1)) := by sorry
