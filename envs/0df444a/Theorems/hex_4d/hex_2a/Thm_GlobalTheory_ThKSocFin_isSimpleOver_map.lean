-- Prove2me | Theorems.hex_4d.hex_2a.Thm_GlobalTheory_ThKSocFin_isSimpleOver_map
-- name    : GlobalTheory.ThKSocFin.isSimpleOver_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:18:11.32707+00:00
-- url     : https://prove2.me/theorems/4d2a3de8-2c00-5fcb-8290-e68c0ca747f1
-- title:
--   Th KSoc Fin: is Simple Over map
-- statement:
--   The Th KSoc Fin construction uses the is Simple Over map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxThetaVanishingGlobal.lean#L23-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxThetaVanishingGlobal.lean#L23-L59

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_6a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleArchimedeanComponents
import Definitions.hex_d1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealmapsIsomorphism
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Definitions.hex_fd.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxThetaVanishingGlobal
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThKSocFin
open GlobalTheory.ThKLocSS
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.ThKSocFin.isSimpleOver_map {T : Set (Module.End ℂ V)} {N S : Submodule ℂ V} (f g : Module.End ℂ V)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) (hfN : ∀ x ∈ N, f x ∈ N) (hgN : ∀ x ∈ N, g x ∈ N)
    (hf : ∀ t ∈ T, ∀ x, t (f x) = f (t x)) (hg : ∀ t ∈ T, ∀ x, t (g x) = g (t x)) (hS : IsSimpleOver T N S) :
    IsSimpleOver T N (S.map f) := by sorry
