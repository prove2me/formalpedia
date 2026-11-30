-- Prove2me | Theorems.hex_5a.hex_b8.Thm_Formalism_L2_SG_Pf_NcS_LT_LtSplSPf_ev_rep
-- name    : Formalism.L2.SG.Pf.NcS.LT.LtSplSPf.ev_rep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:42:04.565299+00:00
-- url     : https://prove2.me/theorems/5ab8b573-093d-5abc-af12-080b2355fb56
-- title:
--   Lt Spl SPf: ev rep
-- statement:
--   The Lt Spl SPf construction uses the ev rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcSSplSPf.lean#L92-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcSSplSPf.lean#L92-L95

import Mathlib
import Definitions.hex_7c.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSSplS
import Definitions.hex_91.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSSplSPf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Polynomial
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.LT
open Formalism.L2.SG.Pf.NcS.LT.LtSplSPf
variable {F E : Type} [Field F] [Field E] [Algebra F E] {K : Type} [Field K] [Algebra F K]

theorem Formalism.L2.SG.Pf.NcS.LT.LtSplSPf.ev_rep (φ : E →ₐ[F] K) (α : E) (a b : K) :
    ev φ (algebraMap K (K ⊗[F] E) a + algebraMap K (K ⊗[F] E) b * ((1 : K) ⊗ₜ[F] α)) =
      a + b * φ α := by sorry
