-- Prove2me | Theorems.hex_8c.hex_c0.Thm_GlobalTheory_AdelicU_mem_frameLat
-- name    : GlobalTheory.AdelicU.mem_frameLat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:23:11.367036+00:00
-- url     : https://prove2.me/theorems/8cc0a91a-ef80-5824-af39-7f1835d36730
-- title:
--   Adelic U: mem frame Lat
-- statement:
--   The Adelic U construction uses the mem frame Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HermitianSpaceBaseLatticeEqFrameLattice.lean#L494-L496
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HermitianSpaceBaseLatticeEqFrameLattice.lean#L494-L496

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta

theorem GlobalTheory.AdelicU.mem_frameLat {E : Type} [Field E] [NumberField E] [StarRing E] (V : HSpace E) (x : Fin V.rank → E) :
    x ∈ frameLat V ↔ ∑ i, x i • V.frame i ∈ V.L0 := by sorry
