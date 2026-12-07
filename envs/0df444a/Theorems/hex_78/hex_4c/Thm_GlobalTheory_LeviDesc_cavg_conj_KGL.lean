-- Prove2me | Theorems.hex_78.hex_4c.Thm_GlobalTheory_LeviDesc_cavg_conj_KGL
-- name    : GlobalTheory.LeviDesc.cavg_conj_KGL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:43:15.277755+00:00
-- url     : https://prove2.me/theorems/784ca72d-9acf-56d8-b723-86c8d699a495
-- title:
--   Levi Desc: cavg conj KGL
-- statement:
--   The Levi Desc construction uses the cavg conj KGL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralParabolicUnfoldLevi.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralParabolicUnfoldLevi.lean#L19-L27

import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Definitions.hex_2a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralSemidirectProductUnfoldingStatement
import Definitions.hex_a7.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockUpperParabolicLeviProjectionUnipotentStatement
import Definitions.hex_af.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTwistedCentralizerBlockIffStatement
import Definitions.hex_a7.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompactPartParabolicCentralizerIffBlockDiagonStatement
import Definitions.hex_46.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerInfConjIntegralGLProdLeCptPartStatement
import Definitions.hex_33.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteIndexLeviSubgroupUnipotentConjIntegrStatement
import Definitions.hex_b7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteParabolicDoubleCosetsOrbitalIntegralStatement
import Definitions.hex_07.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralParabolicUnfoldLevi
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LeviDesc

theorem GlobalTheory.LeviDesc.cavg_conj_KGL : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (w : Pl E) (f : GLw n w → ℂ), (∃ K' : Subgroup (GLw n w), IsOpen (K' : Set (GLw n w)) ∧ IsHecke K' f) → ∀ k ∈ GlobalTheory.LFun.KGL w n, ∀ x, GlobalTheory.LeviDesc.cavg (GlobalTheory.LFun.KGL w n) f (k⁻¹ * x * k) = GlobalTheory.LeviDesc.cavg (GlobalTheory.LFun.KGL w n) f x := by sorry
