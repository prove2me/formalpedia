-- Prove2me | Theorems.hex_5d.hex_10.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_denseBox
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.denseBox
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:41:00.906899+00:00
-- url     : https://prove2.me/theorems/5d102b2b-44a9-567f-94fd-ecf4b4bd9583
-- title:
--   Annihilator Quotient Finite: dense Box
-- statement:
--   The Annihilator Quotient Finite construction uses the dense Box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/DenseBox.lean#L146-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/DenseBox.lean#L146-L149

import Definitions.hex_5f.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_SepIffInjective
import Definitions.hex_be.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CoefSup
import Definitions.hex_05.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoEvLow
import Definitions.hex_b1.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_dvrFinite
import Definitions.hex_f1.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OneVar
import Definitions.hex_91.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_ExistsPt
import Definitions.hex_e7.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_CopNormLt
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_59.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_DenseBox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite UpperTheory.V.HV UpperTheory.V.Alg

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.denseBox :
    ∀ (l : ℕ) [Fact l.Prime] (c : Coef l) (D : ℕ) (Z : Fin D → Set (PadicAlgCl l)), (∀ i, (Z i).Infinite) → (∀ i, ∀ z ∈ Z i, ‖z‖ < 1) → Sep {y : MvPowerSeries (Fin D) c.O →ₐ[c.O] PadicAlgCl l | ∀ i, y (MvPowerSeries.X i) ∈ Z i} := by sorry
