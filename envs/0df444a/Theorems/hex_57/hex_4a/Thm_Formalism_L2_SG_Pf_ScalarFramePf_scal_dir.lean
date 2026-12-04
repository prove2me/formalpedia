-- Prove2me | Theorems.hex_57.hex_4a.Thm_Formalism_L2_SG_Pf_ScalarFramePf_scal_dir
-- name    : Formalism.L2.SG.Pf.ScalarFramePf.scal_dir
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:12:25.029562+00:00
-- url     : https://prove2.me/theorems/574a4f1a-28fb-5bab-8bbd-e5737d4dce8b
-- title:
--   Scalar Frame Pf: scal dir
-- statement:
--   The Scalar Frame Pf construction uses the scal dir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfJ.lean#L47-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfJ.lean#L47-L130

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfI
import Definitions.hex_ae.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfJ
import Theorems.hex_9a.hex_6b.Thm_PI_PairCorankPos_W_hT_swap
import Theorems.hex_81.hex_88.Thm_PI_ScalarPairDr_W_fvec_castSucc
import Theorems.hex_08.hex_44.Thm_PI_ScalarPairDr_W_fvec_last
import Theorems.hex_9d.hex_a7.Thm_PI_ScalarPairDr_W_hT_smul_left
import Theorems.hex_35.hex_e5.Thm_PI_ScalarPairDr_W_hT_swap
import Theorems.hex_be.hex_06.Thm_PI_ScalarPairDr_W_mem_orth
import Theorems.hex_b1.hex_f4.Thm_PI_ScalarPairDr_W_mem_orth_Xplus
import Theorems.hex_0e.hex_6c.Thm_PI_ScalarPairDr_W_orth_orth
import Theorems.hex_23.hex_86.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_fvec_castSucc
import Theorems.hex_a3.hex_a5.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_fvec_last
import Theorems.hex_6a.hex_62.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_mem_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ScalarFramePf
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
open PI.ScalarPairDr.W (mem_orth hT_swap orth_orth fvec_castSucc fvec_last mem_orth_Xplus hT_smul_left)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (Λ : Submodule (𝓞 D.host.E) (VS D).V) {T T' : D.host.E}

theorem Formalism.L2.SG.Pf.ScalarFramePf.scal_dir (F : LFlag (VS D) D.R.rS T) (F₁ F₂ : LFlag (VS D) D.R.rS T')
    (hz : F.zt = F.fl.z) (hz₁ : F₁.zt = F₁.fl.z) (hz₂ : F₂.zt = F₂.fl.z) (hT0 : T ≠ 0)
    (hU2 : UUE Λ F F₂ = Submodule.span D.host.E (Set.range (Sum.elim F.fl.fvec F₂.fl.fvec)))
    (htr : ∀ y ∈ UUE Λ F F₂, y ∈ orth (VS D) (Xplus F) → y ∈ UUE Λ F F₁)
    (hsc : ∀ y, y ∈ Ylift Λ F F₁ → y ∈ Ylift Λ F F₂ → ∀ α α', SgRel F F₂ y 0 α α' → SgRel F F₁ y 0 α α')
    (hind : LinearIndependent D.host.E F₁.fl.fvec)
    (hD1 : GDl F.fl.fvec F₁.fl.fvec (D.R.rS + 1) ≠ 0) :
    (∃ x ∈ Xsp F, GDl F.fl.fvec F₂.fl.fvec (D.R.rS + 1) • Gom' F.fl.fvec F₁.fl.fvec =
      GDl F.fl.fvec F₁.fl.fvec (D.R.rS + 1) • (Gom' F.fl.fvec F₂.fl.fvec - x)) ∧
    GDl F.fl.fvec F₁.fl.fvec (D.R.rS + 1) * GDl F.fl.fvec F₂.fl.fvec D.R.rS =
      GDl F.fl.fvec F₂.fl.fvec (D.R.rS + 1) * GDl F.fl.fvec F₁.fl.fvec D.R.rS := by sorry
