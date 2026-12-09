-- Prove2me | Theorems.hex_8f.hex_ec.Thm_GlobalTheory_VacLinW_symp_add_right
-- name    : GlobalTheory.VacLinW.symp_add_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:11:29.734602+00:00
-- url     : https://prove2.me/theorems/8fec876f-1dae-5014-9b5b-fc373bec0a51
-- title:
--   Vac Lin W: symp add right
-- statement:
--   The Vac Lin W construction uses the symp add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitBasisWittModelLocal.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitBasisWittModelLocal.lean#L41-L44

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_25.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearWittModelLocalStatement
import Definitions.hex_af.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceSymplecticSelfZeroSplitSupported
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_6f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergLatticeSelfDualEveryFinitePlace
import Definitions.hex_0e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceTensorLatticeComponentIntegralStatement
import Definitions.hex_e9.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorLatticePointOfIntegralSplitPlaceCoorStatement
import Definitions.hex_c7.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportedAdeleSplitPlaceMatrixCoordinateEqStatement
import Definitions.hex_1d.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeAtFinitePlaceEqSumSplitPlacePartsStatement
import Definitions.hex_73.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitBasisWittModelLocal
import Theorems.hex_49.hex_9b.Thm_GlobalTheory_LatVacArith_symp_add_right
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_16.hex_ce.Thm_GlobalTheory_VacIndic_symp_add_right
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.KSplit
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.VacLinW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}

theorem GlobalTheory.VacLinW.symp_add_right (ξ : AE F E) (JA : Matrix (Fin n) (Fin n) (AE F E)) (JB : Matrix (Fin d) (Fin d) (AE F E))
    (x y y' : Matrix (Fin n) (Fin d) (AE F E)) :
    symp (cA σ) ξ JA JB x (y + y') = symp (cA σ) ξ JA JB x y + symp (cA σ) ξ JA JB x y' := by sorry
