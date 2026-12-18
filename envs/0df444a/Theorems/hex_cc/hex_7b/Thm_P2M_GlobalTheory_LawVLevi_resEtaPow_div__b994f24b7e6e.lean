-- Prove2me | Theorems.hex_cc.hex_7b.Thm_P2M_GlobalTheory_LawVLevi_resEtaPow_div__b994f24b7e6e
-- name    : P2M_GlobalTheory_LawVLevi_resEtaPow_div__b994f24b7e6e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T12:00:57.536715+00:00
-- url     : https://prove2.me/theorems/cc7be398-cea0-544b-b9e6-de225a45efd6
-- title:
--   P2 M Global Theory Law VLevi res Eta Pow div  b994f24b7e6e: P2 M Global Theory Law VLevi res Eta Pow div  b994f24b7e6e
-- statement:
--   The P2 M Global Theory Law VLevi res Eta Pow div  b994f24b7e6e construction uses the P2 M Global Theory Law VLevi res Eta Pow div  b994f24b7e6e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLeviTriplePair.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLeviTriplePair.lean#L16-L24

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

theorem P2M_GlobalTheory_LawVLevi_resEtaPow_div__b994f24b7e6e {R E : Type} [CommRing R] [CommRing E] [Algebra R E] [Invertible (2 : R)] {K : Subgroup Rˣ}
    {χ₁ χ₂ : Eˣ →* Circle} {m n : ℕ} (h₁ : ResEtaPow K χ₁ m) (h₂ : ResEtaPow K χ₂ n) :
    ResEtaPow K (χ₁ / χ₂) (m + n) := by sorry

alias «GlobalTheory».«LawVLevi».«resEtaPow_div'» := P2M_GlobalTheory_LawVLevi_resEtaPow_div__b994f24b7e6e
