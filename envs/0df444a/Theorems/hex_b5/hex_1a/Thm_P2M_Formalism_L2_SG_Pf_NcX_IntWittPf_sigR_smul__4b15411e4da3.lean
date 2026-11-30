-- Prove2me | Theorems.hex_b5.hex_1a.Thm_P2M_Formalism_L2_SG_Pf_NcX_IntWittPf_sigR_smul__4b15411e4da3
-- name    : P2M_Formalism_L2_SG_Pf_NcX_IntWittPf_sigR_smul__4b15411e4da3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:58:12.388249+00:00
-- url     : https://prove2.me/theorems/b51acbda-1a02-59de-938d-a1a9e9403a8d
-- title:
--   P2 M Formalism L2 SG Pf Nc X Int Witt Pf sig R smul  4b15411e4da3: P2 M Formalism L2 SG Pf Nc X Int Witt Pf sig R smul  4b15411e4da3
-- statement:
--   The P2 M Formalism L2 SG Pf Nc X Int Witt Pf sig R smul  4b15411e4da3 construction uses the P2 M Formalism L2 SG Pf Nc X Int Witt Pf sig R smul  4b15411e4da3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXIntWittOEv.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXIntWittOEv.lean#L48-L53

import Mathlib
import Definitions.hex_38.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXKfOrb
import Definitions.hex_0a.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittOEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.IntWittPf
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol NumberField IsDedekindDomain Filter
  Matrix Formalism.L2.SG.Pf.NcX.KfOrbPf
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))

theorem P2M_Formalism_L2_SG_Pf_NcX_IntWittPf_sigR_smul__4b15411e4da3 (σ : E →ₐ[F] E) (c : Fv F v) (x : Fv F v ⊗[F] E) :
    sigR (Fv F v) σ (c • x) = c • sigR (Fv F v) σ x := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcX».«IntWittPf».«sigR_smul'» := P2M_Formalism_L2_SG_Pf_NcX_IntWittPf_sigR_smul__4b15411e4da3
