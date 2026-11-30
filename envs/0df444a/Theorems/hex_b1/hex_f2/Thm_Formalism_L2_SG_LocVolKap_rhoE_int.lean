-- Prove2me | Theorems.hex_b1.hex_f2.Thm_Formalism_L2_SG_LocVolKap_rhoE_int
-- name    : Formalism.L2.SG.LocVolKap.rhoE_int
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:53:39.287156+00:00
-- url     : https://prove2.me/theorems/b1f2a7e5-9908-5432-bc95-9d915e2822df
-- title:
--   Loc Vol Kap: rho E int
-- statement:
--   The Loc Vol Kap construction uses the rho E int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolKap.lean#L195-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolKap.lean#L195-L231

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

theorem Formalism.L2.SG.LocVolKap.rhoE_int (t : I.E ⊗[I.F] Af I.F) (ht : t ∈ Formalism.MainNotions.S.IntAf I.F I.E) :
    ∀ y ∈ latLoc (E := I.E) v (I.L : Set (Fin I.n → I.E)),
      rhoE I v t • y ∈ latLoc (E := I.E) v (I.L : Set (Fin I.n → I.E)) := by sorry
