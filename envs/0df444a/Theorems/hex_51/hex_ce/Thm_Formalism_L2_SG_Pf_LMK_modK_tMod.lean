-- Prove2me | Theorems.hex_51.hex_ce.Thm_Formalism_L2_SG_Pf_LMK_modK_tMod
-- name    : Formalism.L2.SG.Pf.LMK.modK_tMod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:31:54.096496+00:00
-- url     : https://prove2.me/theorems/51ce8931-12aa-50c9-a6d3-9d099541504c
-- title:
--   LMK: mod K t Mod
-- statement:
--   The LMK construction uses the mod K t Mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModelKSN.lean#L171-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModelKSN.lean#L171-L240

import Mathlib
import Definitions.hex_cc.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKS
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKSN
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
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LMK
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.L2.SG.Pf.LMK.modK_tMod {δ : ∀ p : PlF D, (D.s.atP p).Fp} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
    (hA : ∀ p, Agree δ M p) (p : PlF D) (ν s : ℕ) {t : D.host.E} (ht : t ≠ 0) :
    A5.modK (M p).R (tMod δ p ν s t) =
      ((A5.modK (M p).R (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (δ p))) ^ ν)⁻¹ *
        A5.modK (M p).R ((D.s.atP p).ιE t) *
        (A5.modK (M p).R ((D.s.atP p).ιE ((Lat.gS D : ℕ) : D.host.E)))⁻¹ := by sorry
