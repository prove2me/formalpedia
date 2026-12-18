-- Prove2me | Theorems.hex_5d.hex_45.Thm_P2M_GlobalTheory_LawVLevi_isHecke_div__e617767c02c8
-- name    : P2M_GlobalTheory_LawVLevi_isHecke_div__e617767c02c8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T11:57:56.30606+00:00
-- url     : https://prove2.me/theorems/5d459a44-32b6-5d4e-95fd-9ababb82822e
-- title:
--   P2 M Global Theory Law VLevi is Hecke div  e617767c02c8: P2 M Global Theory Law VLevi is Hecke div  e617767c02c8
-- statement:
--   The P2 M Global Theory Law VLevi is Hecke div  e617767c02c8 construction uses the P2 M Global Theory Law VLevi is Hecke div  e617767c02c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLeviTriplePair.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLeviTriplePair.lean#L26-L28

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSecondVariableStatement
import Definitions.hex_14.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleDescendsToSmallerGeometryStatement
import Definitions.hex_f9.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleSmallerGeometryThetaCompatStatement
import Definitions.hex_d7.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleSmallerGeometryEisensteinStatement
import Definitions.hex_6a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLeviTriplePair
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.LawVLevi

theorem P2M_GlobalTheory_LawVLevi_isHecke_div__e617767c02c8 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {χ₁ χ₂ : Chr F E}
    (h₁ : IsHecke F E χ₁) (h₂ : IsHecke F E χ₂) : IsHecke F E (χ₁ / χ₂) := by sorry

alias «GlobalTheory».«LawVLevi».«isHecke_div'» := P2M_GlobalTheory_LawVLevi_isHecke_div__e617767c02c8
