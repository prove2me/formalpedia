-- Prove2me | Theorems.hex_9f.hex_fc.Thm_GlobalTheory_LatAdLoc_eps_smul_inv_mulVec
-- name    : GlobalTheory.LatAdLoc.eps_smul_inv_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:44:14.780689+00:00
-- url     : https://prove2.me/theorems/9ffc491f-4185-5eab-afc3-3c5a3c877603
-- title:
--   Lat Ad Loc: eps smul inv mul Vec
-- statement:
--   The Lat Ad Loc construction uses the eps smul inv mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HermitianLocalisationAdelicPointLatticeEq.lean#L107-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HermitianLocalisationAdelicPointLatticeEq.lean#L107-L121

import Mathlib
import Definitions.hex_64.hex_58.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_IsOrthCo
import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_84.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapApply
import Definitions.hex_92.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianLocalisationAdelicPointLatticeEq
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P Formalism.L2.PairingIndexBounds.F
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.LatAdLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ι" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)

theorem GlobalTheory.LatAdLoc.eps_smul_inv_mulVec {N : ℕ} (v : HeightOneSpectrum (𝓞 F)) (x x₁ : GL (Fin N) (E ⊗[F] 𝔸))
    (h : bc (prV (E := E) v) x₁ = bc (prV (E := E) v) x) (z : Fin N → E ⊗[F] 𝔸) :
    afsplitEps E v • (((x₁⁻¹ : GL (Fin N) (E ⊗[F] 𝔸)) : Matrix (Fin N) (Fin N) (E ⊗[F] 𝔸)) *ᵥ z) =
      afsplitEps E v • (((x⁻¹ : GL (Fin N) (E ⊗[F] 𝔸)) : Matrix (Fin N) (Fin N) (E ⊗[F] 𝔸)) *ᵥ z) := by sorry
