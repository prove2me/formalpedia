-- Prove2me | Theorems.hex_c8.hex_46.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_gam_mk
-- name    : Formalism.L2.SG.Pf.OrthogonalProjections.gam_mk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:02:30.518275+00:00
-- url     : https://prove2.me/theorems/c84615d5-cc09-53a0-a86a-5d702558ffeb
-- title:
--   Orthogonal Projections: gam mk
-- statement:
--   The Orthogonal Projections construction uses the gam mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/OrthProjectionOfMemCompl.lean#L108-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/OrthProjectionOfMemCompl.lean#L108-L118

import Mathlib
import Definitions.hex_d2.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SummandLocalization
import Definitions.hex_fd.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_OrthProjectionOfMemCompl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.OrthogonalProjections
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.G6
variable {K F V : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F]
  [Algebra F K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {U : Submodule K V} {hc : IsCompl U (orthK h U)}
  {M T Λ : Submodule (𝓞 K) V} {𝔭 : Ideal (𝓞 F)}

theorem Formalism.L2.SG.Pf.OrthogonalProjections.gam_mk (hG : Good hc M T 𝔭 Λ) {x : V} (hx : x ∈ Λ) :
    gam hG (Submodule.Quotient.mk ⟨prO hc x, hG.iU x hx⟩) =
      Submodule.Quotient.mk ⟨prO hc.symm x, hG.iW x hx⟩ := by sorry
