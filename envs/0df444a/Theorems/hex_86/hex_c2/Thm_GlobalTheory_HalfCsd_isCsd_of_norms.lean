-- Prove2me | Theorems.hex_86.hex_c2.Thm_GlobalTheory_HalfCsd_isCsd_of_norms
-- name    : GlobalTheory.HalfCsd.isCsd_of_norms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:38:32.763718+00:00
-- url     : https://prove2.me/theorems/86c2c6d3-64b4-5dbe-96c6-9c74a7cc4c11
-- title:
--   Half Csd: is Csd of norms
-- statement:
--   The Half Csd construction uses the is Csd of norms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateSymplecticCharacterExists.lean#L144-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateSymplecticCharacterExists.lean#L144-L178

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_dc.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterRestriction
import Definitions.hex_aa.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterOfIdeleClass
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_23.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateSymplecticCharacterExists
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.CuspRep
noncomputable section
open GlobalTheory GlobalTheory.HalfCsd
open Formalism.L2.Host (HChar infDiag upF etaInf)
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.HalfCsd.isCsd_of_norms (H : HChar E)
    (h1 : ∀ u, H.1 (finId E u) * H.1 (finId E (Units.map (conjFin (IsCMField.complexConj E).toRingEquiv).toMonoidHom u)) = 1)
    (h2 : ∀ k : Eˣ, H.inf k * H.inf (Units.map (IsCMField.complexConj E).toRingEquiv.toMonoidHom k) = 1) :
    (CG.ofChar H).IsCsd := by sorry
