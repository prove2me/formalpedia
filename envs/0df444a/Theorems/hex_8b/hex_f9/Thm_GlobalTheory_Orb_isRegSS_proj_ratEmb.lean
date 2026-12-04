-- Prove2me | Theorems.hex_8b.hex_f9.Thm_GlobalTheory_Orb_isRegSS_proj_ratEmb
-- name    : GlobalTheory.Orb.isRegSS_proj_ratEmb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:27:34.61637+00:00
-- url     : https://prove2.me/theorems/8bf9bef0-f546-5988-b29c-43111c5a8af9
-- title:
--   Orb: is Reg SS proj rat Emb
-- statement:
--   The Orb construction uses the is Reg SS proj rat Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCyclicOfFiniteQuotient.lean#L316-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCyclicOfFiniteQuotient.lean#L316-L318

import Mathlib
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_46.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormEqFixedUnitHenselian
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormEqXModMonicOfAdicCompleteInvolution
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCyclicOfFiniteQuotient
import Theorems.hex_d6.hex_d6.Thm_GlobalTheory_ClassParam_exists_cyclic
import Theorems.hex_c6.hex_11.Thm_GlobalTheory_ClassParam_krylov_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Matrix Polynomial GlobalTheory.AdelicU NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.ClassParam (krylov exists_cyclic krylov_map)
open Formalism.UG (cT IsHerm cT_mul cT_one)
open scoped TensorProduct Topology Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
omit [NumberField E]

theorem GlobalTheory.Orb.isRegSS_proj_ratEmb {γ : GRat σ J} (hγ : IsRegSS γ.1.1) (v : HeightOneSpectrum (𝓞 F)) :
    IsRegSS (matHom _ σ J (proj σ J v (ratEmb σ J γ))).1 := by sorry
