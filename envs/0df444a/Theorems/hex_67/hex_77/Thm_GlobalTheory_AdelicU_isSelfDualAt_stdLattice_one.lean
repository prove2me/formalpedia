-- Prove2me | Theorems.hex_67.hex_77.Thm_GlobalTheory_AdelicU_isSelfDualAt_stdLattice_one
-- name    : GlobalTheory.AdelicU.isSelfDualAt_stdLattice_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:22:53.555413+00:00
-- url     : https://prove2.me/theorems/67771e5c-bda0-58d2-a16a-815f3e9fe2c2
-- title:
--   Adelic U: is Self Dual At std Lattice one
-- statement:
--   The Adelic U construction uses the is Self Dual At std Lattice one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HermitianSpaceBaseLatticeEqFrameLattice.lean#L226-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HermitianSpaceBaseLatticeEqFrameLattice.lean#L226-L243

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
omit [NumberField E]

theorem GlobalTheory.AdelicU.isSelfDualAt_stdLattice_one (v : HeightOneSpectrum (𝓞 F)) :
    IsSelfDualAt σ (1 : Matrix (Fin n) (Fin n) E) (stdLattice E n) v := by sorry
