-- Prove2me | Theorems.hex_50.hex_30.Thm_UpperTheory_V_Pa_Det_blockForm
-- name    : UpperTheory.V.Pa.Det.blockForm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T22:40:17.369647+00:00
-- url     : https://prove2.me/theorems/50304363-a7d7-54ce-a015-b410fcb2fd17
-- title:
--   Det: block Form
-- statement:
--   The Det construction uses the block Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DeterminantPadicFree/BlockForm.lean#L235-L436
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DeterminantPadicFree/BlockForm.lean#L235-L436

import Definitions.hex_76.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_FrameWith
import Definitions.hex_a7.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_SpanDesc
import Definitions.hex_25.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IrredIffSpan
import Definitions.hex_d5.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DensityProd
import Definitions.hex_f2.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IntertwinerIso
import Definitions.hex_6c.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_BlockForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa

theorem UpperTheory.V.Pa.Det.blockForm :
    ∀ {l : ℕ} [Fact l.Prime] {F : GFrame l} {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] {n : ℕ} {r : Resid F O n} (x : Point r), 0 < n → x.TypeI ∨ x.TypeE → ∃ (a : ℕ) (Q : GL (Fin n) x.Fr), 1 ≤ a ∧ a ≤ n ∧ (x.TypeI → a = n) ∧ (∀ g, ((Q * x.ρF g * Q⁻¹ : GL (Fin n) x.Fr) : Matrix (Fin n) (Fin n) x.Fr) ∈ Ev x.Fr x.Fr n a) ∧ Submodule.span x.Fr ((fun g => ((Q * x.ρF g * Q⁻¹ : GL (Fin n) x.Fr) : Matrix (Fin n) (Fin n) x.Fr)) '' (F.G' : Set F.G₀)) = Ev x.Fr x.Fr n a ∧ ((Q⁻¹ : GL (Fin n) x.Fr) : Matrix (Fin n) (Fin n) x.Fr)ᵀ * (x.P : Matrix (Fin n) (Fin n) x.A).map (algebraMap x.A x.Fr) * ((Q⁻¹ : GL (Fin n) x.Fr) : Matrix (Fin n) (Fin n) x.Fr) ∈ Ev x.Fr x.Fr n a := by sorry
