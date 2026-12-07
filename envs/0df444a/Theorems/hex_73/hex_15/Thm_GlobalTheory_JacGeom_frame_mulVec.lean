-- Prove2me | Theorems.hex_73.hex_15.Thm_GlobalTheory_JacGeom_frame_mulVec
-- name    : GlobalTheory.JacGeom.frame_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:17:13.808255+00:00
-- url     : https://prove2.me/theorems/73158eca-6c98-537a-b395-6f83e8e20742
-- title:
--   Jac Geom: frame mul Vec
-- statement:
--   The Jac Geom construction uses the frame mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBThetaDescentIdentity.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBThetaDescentIdentity.lean#L79-L82

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_8f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsJacMapZero
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_09.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryMatrixSurjective
import Definitions.hex_05.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConduct
import Definitions.hex_5d.hex_cf.Def_Development_AutomorphicArithmetic_LocalEmbeddings_OppLagr
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_55.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFieldNormValuation
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaDescentIdentity
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.JacGeom
open Matrix
variable {K : Type} [CommRing K] {D M : Type} [Fintype D] [DecidableEq D] [Fintype M] [DecidableEq M]
omit [Fintype D] [DecidableEq D] [DecidableEq M]

theorem GlobalTheory.JacGeom.frame_mulVec (x : D → K) (ι : Matrix D M K) (y : D → K) (p : Fin 1 → K) (z : M → K) (q : Fin 1 → K) :
    frame x ι y *ᵥ Sum.elim p (Sum.elim z q) = p 0 • x + ι *ᵥ z + q 0 • y := by sorry
