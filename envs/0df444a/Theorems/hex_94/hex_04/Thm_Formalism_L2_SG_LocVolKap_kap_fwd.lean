-- Prove2me | Theorems.hex_94.hex_04.Thm_Formalism_L2_SG_LocVolKap_kap_fwd
-- name    : Formalism.L2.SG.LocVolKap.kap_fwd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:53:37.91428+00:00
-- url     : https://prove2.me/theorems/9404e3cd-73be-5615-bef6-b6e17f922293
-- title:
--   Loc Vol Kap: kap fwd
-- statement:
--   The Loc Vol Kap construction uses the kap fwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolKap.lean#L319-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolKap.lean#L319-L338

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_2a.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolKap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocVolKap
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.HidaSetting
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable (I : Formalism.MainNotions.S.AutInst) (v : HeightOneSpectrum (𝓞 I.F))

theorem Formalism.L2.SG.LocVolKap.kap_fwd (x : I.Gf) (hx : x ∈ I.Kset) (y : Fin I.n → Fv I.F v ⊗[I.F] I.E)
    (hy : y ∈ latLoc (E := I.E) v (I.L : Set (Fin I.n → I.E))) :
    (I.fmat x).map (rhoE I v) *ᵥ y ∈ latLoc (E := I.E) v (I.L : Set (Fin I.n → I.E)) := by sorry
