-- Prove2me | Theorems.hex_c1.hex_aa.Thm_GlobalTheory_Mem_LocalPack_pack_eq
-- name    : GlobalTheory.Mem.LocalPack.pack_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T02:56:31.346803+00:00
-- url     : https://prove2.me/theorems/c1aa907f-351d-5bf5-8c38-ac719aa09c41
-- title:
--   Local Pack: pack eq
-- statement:
--   The Local Pack construction uses the pack eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/TieEmbeddingCastLevelTie.lean#L84-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/TieEmbeddingCastLevelTie.lean#L84-L95

import Mathlib
import Definitions.hex_bf.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FrobOrderSpec
import Definitions.hex_9d.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_TiedRec
import Definitions.hex_c6.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieIwLevTieOf
import Definitions.hex_ca.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_CmpHyp0P
import Definitions.hex_ac.hex_2b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_SelfDualAtColLevel
import Definitions.hex_9e.hex_81.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_GTiedFOfIsRecCEv
import Definitions.hex_13.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecThm
import Definitions.hex_7c.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TieEmbeddingCastLevelTie
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G NumberField IsDedekindDomain Formalism.UG Formalism.L2.Forms
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LocalPack
attribute [local instance] Formalism.BasicNotions.factResChar Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.Mem.LocalPack.pack_eq (D : D7) (u : D.what₂.Word)
    (Lc : ColLevel D.R D.host.F D.host.E D.sp D.host.g (D.mem u).C (D.mem u).A (D.clsLat u)) (w : D.what₂.places.Pl)
    (h5 : 5 ≤ D.what₂.places.resChar w) (h2 : 2 ≤ nFr D (D.what₂.places.resChar w))
    (he : Even (nFr D (D.what₂.places.resChar w)))
    (I : LocId Lc (D.what₂.places.resChar w) (nOrb (zH D.R.toFrame (hP D (D.what₂.places.resChar w))))
      (WQ (D.what₂.places.resChar w) (nFr D (D.what₂.places.resChar w)))
      (QQ (D.what₂.places.resChar w) (nFr D (D.what₂.places.resChar w))))
    (ψ : Formalism.L2.Herm.awayFrom₂ Lc (D.what₂.places.resChar w) →* (ORec D w (nFr D (D.what₂.places.resChar w)))ˣ) :
    pack D u Lc w h5 h2 he I ψ = locPackC D u Lc w h5 h2 he I ψ := by sorry
