-- Prove2me | Theorems.hex_8e.hex_1a.Thm_GlobalTheory_BotInert_mem_latD_iff
-- name    : GlobalTheory.BotInert.mem_latD_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:27:35.212301+00:00
-- url     : https://prove2.me/theorems/8e1aa1ac-1821-5207-92cb-62bd0b5a5d73
-- title:
--   Bot Inert: mem lat D iff
-- statement:
--   The Bot Inert construction uses the mem lat D iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingIntegralOrbitDecomposition.lean#L180-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingIntegralOrbitDecomposition.lean#L180-L191

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ec.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenEqOneOfDiag
import Definitions.hex_ed.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergInvariantAdmissibleFormEqMulDiagonalIn
import Definitions.hex_36.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbs
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_8f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianSelfDualLatticeSplitPlaceDictionary
import Definitions.hex_b7.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalStabilizerMem
import Definitions.hex_f8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerLocallyCompact
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAndIwasawaOf
import Definitions.hex_75.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIsSphSec
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedDoublingIntegralInertPlace
import Definitions.hex_09.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingIntegralOrbitDecomposition
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
noncomputable section
open GlobalTheory GlobalTheory.BotInert
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ} {X : Spc F E n} {X₂ : Spc F E (n + n)}

theorem GlobalTheory.BotInert.mem_latD_iff (v : Pl F) (z : Fin n ⊕ Fin n → AE F E) : z ∈ GlobalTheory.DblVac.latD X v ↔ At (evFin F v) z ∧
    (fun j => compFin F E v (z (finSumFinEquiv.symm j))) ∈ latLoc F (sumLat finSumFinEquiv X.L X.L) v := by sorry
