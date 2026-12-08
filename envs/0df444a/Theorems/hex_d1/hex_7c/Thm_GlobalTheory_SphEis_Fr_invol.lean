-- Prove2me | Theorems.hex_d1.hex_7c.Thm_GlobalTheory_SphEis_Fr_invol
-- name    : GlobalTheory.SphEis.Fr.invol
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T06:06:17.909418+00:00
-- url     : https://prove2.me/theorems/d17cb050-74ca-5844-bca4-d4dbd63cdf17
-- title:
--   Fr: invol
-- statement:
--   The Fr construction uses the invol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicFrameDecompositionSubgroupProperties.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicFrameDecompositionSubgroupProperties.lean#L18-L20

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_0f.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactUnipFlag
import Definitions.hex_71.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicFrameDecompositionSubgroupProperties
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_a1.hex_50.Thm_GlobalTheory_WeilM_IsQuad_invol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
noncomputable section
open GlobalTheory GlobalTheory.SphEis
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {j m : ℕ}
  {C D : Matrix (Fin n) (Fin j) E} {Z : Matrix (Fin n) (Fin m) E} {J₀ : Matrix (Fin m) (Fin m) E}

theorem GlobalTheory.SphEis.Fr.invol (hF : Fr σ J C D Z J₀) (x : E) : σ (σ x) = x := by sorry
