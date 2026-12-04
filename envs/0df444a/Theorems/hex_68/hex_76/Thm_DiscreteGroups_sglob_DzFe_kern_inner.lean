-- Prove2me | Theorems.hex_68.hex_76.Thm_DiscreteGroups_sglob_DzFe_kern_inner
-- name    : DiscreteGroups.sglob.DzFe.kern_inner
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:05:39.102091+00:00
-- url     : https://prove2.me/theorems/68767291-9bcd-5306-b297-49048c17e343
-- title:
--   Dz Fe: kern inner
-- statement:
--   The Dz Fe construction uses the kern inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeMat.lean#L178-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeMat.lean#L178-L207

import Mathlib
import Definitions.hex_c4.hex_9a.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeCut
import Definitions.hex_60.hex_79.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeSv
import Definitions.hex_07.hex_b3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeOrth
import Definitions.hex_08.hex_a7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open GlobalTheory.GLq GlobalTheory.Whittaker GlobalTheory.SmGL Matrix
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
variable (ψ₀ : AddChar (ZMod g) Circle) (τ : FDRep ℂ (Gn g (m + 1)))

theorem DiscreteGroups.sglob.DzFe.kern_inner (hψ : ψ₀ ≠ 1) (j : ℕ) (y : Mt g (m + 1)) (N : SIdx m → ZMod g) :
    ∑ b : JIdx m j → ZMod g, (ψ₀ (-superDiag (umGL N)) : ℂ) * (ψ₀ (trace (Um N * Hm (bcol b) * y)) : ℂ) =
      (if ∀ i : Fin (m + 1), (i : ℕ) ≤ j → y 0 i = 0 then (g : ℂ) ^ Fintype.card (JIdx m j) else 0) *
        ((ψ₀ (trace y - y 0 0) : ℂ) * (ψ₀ (-superDiag (umGL N) + ∑ p : SIdx m, N p * y p.1.2 p.1.1) : ℂ)) := by sorry
