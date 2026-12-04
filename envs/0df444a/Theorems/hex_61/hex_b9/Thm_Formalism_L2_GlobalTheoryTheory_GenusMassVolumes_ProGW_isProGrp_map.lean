-- Prove2me | Theorems.hex_61.hex_b9.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ProGW_isProGrp_map
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW.isProGrp_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:49:04.682798+00:00
-- url     : https://prove2.me/theorems/61b91d64-1fd1-5df8-bb5e-0c938f83b553
-- title:
--   Pro GW: is Pro Grp map
-- statement:
--   The Pro GW construction uses the is Pro Grp map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/LevelsProGOfSplitAlgebra.lean#L41-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/LevelsProGOfSplitAlgebra.lean#L41-L50

import Mathlib
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_10.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_ProGTransfer
import Definitions.hex_64.hex_6c.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_OneAddPowOfSq
import Definitions.hex_ec.hex_b4.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_SmallOrderPrimeLogSumBound
import Definitions.hex_ea.hex_09.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_GramDetIsUnit
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_03.hex_29.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_LevelsProGOfSplitAlgebra
import Theorems.hex_c7.hex_eb.Thm_Formalism_L2_G_Triv_SmallOrderPrimeLogSumBound
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Topology Filter
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
open Formalism.UG.P

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW.isProGrp_map {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
    [IsTopologicalGroup G₂] (g : ℕ) (hg : g.Prime) (f : G₁ →* G₂) (hf : Continuous f) (H : Subgroup G₁)
    (hc : IsCompact (H : Set G₁)) (hp : ∀ x ∈ H, Tendsto (fun m : ℕ => x ^ (g ^ m)) atTop (𝓝 1)) :
    IsProGrp g (H.map f) := by sorry
