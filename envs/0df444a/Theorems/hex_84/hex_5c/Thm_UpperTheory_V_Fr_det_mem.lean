-- Prove2me | Theorems.hex_84.hex_5c.Thm_UpperTheory_V_Fr_det_mem
-- name    : UpperTheory.V.Fr.det_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:51:58.994669+00:00
-- url     : https://prove2.me/theorems/845ccffa-71d2-448e-86b9-b71154d71b26
-- title:
--   Fr: det mem
-- statement:
--   The Fr construction uses the det mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/DetMem.lean#L5-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/DetMem.lean#L5-L35

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_ba.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_DetMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr

theorem UpperTheory.V.Fr.det_mem :
    ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] {F : Frame l (ResidueField O)} {C₀ : ℕ} {n : ℕ}, F.Ok C₀ → (n = 2 ∨ n = 3) → ∀ S : Space O F n, ∀ (m : ℕ) (g : Fin m → F.G0) (α : Fin m →₀ ℕ), MvPolynomial.coeff α (∑ a, (MvPolynomial.X a : MvPolynomial (Fin m) S.R) • (S.ρ.r (g a)).map MvPolynomial.C).det ∈ S.B := by sorry
