-- Prove2me | Theorems.hex_95.hex_61.Thm_Formalism_L2_SG_Pf_NcX_LT_WSp_indep_coord
-- name    : Formalism.L2.SG.Pf.NcX.LT.WSp.indep_coord
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:37:32.167901+00:00
-- url     : https://prove2.me/theorems/9561d521-25c2-5f26-8a45-28226a7f8583
-- title:
--   WSp: indep coord
-- statement:
--   The WSp construction uses the indep coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXWSp.lean#L35-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXWSp.lean#L35-L50

import Mathlib
import Definitions.hex_35.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXSplS
import Definitions.hex_d0.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXGLP
import Definitions.hex_ed.hex_01.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXWSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.LT
open Formalism.L2.SG.Pf.NcX.LT.WSp
variable {K S : Type*} [Field K] [CommRing S] (π π' : S →+* K)

theorem Formalism.L2.SG.Pf.NcX.LT.WSp.indep_coord {n m : ℕ} (hinj : ∀ s t, π s = π t → π' s = π' t → s = t)
    (hsur : ∀ p : K, ∃ s, π s = p ∧ π' s = 0) (X : Fin m → Fin n → S) (hX : LinearIndependent S X) :
    LinearIndependent K (fun j i => π (X j i)) := by sorry
