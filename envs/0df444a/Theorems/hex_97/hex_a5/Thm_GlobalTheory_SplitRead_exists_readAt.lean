-- Prove2me | Theorems.hex_97.hex_a5.Thm_GlobalTheory_SplitRead_exists_readAt
-- name    : GlobalTheory.SplitRead.exists_readAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:08:18.661343+00:00
-- url     : https://prove2.me/theorems/97a520ca-3cbe-595d-8cc1-963abca4bfbe
-- title:
--   Split Read: exists read At
-- statement:
--   The Split Read construction uses the exists read At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ExistsReadingLaws.lean#L130-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ExistsReadingLaws.lean#L130-L169

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_19.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsParahoricVec
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsReadingLaws
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitRead
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne GlobalTheory.ThetaExh GlobalTheory.RowTie GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}

theorem GlobalTheory.SplitRead.exists_readAt (T : WDTie N A) (i : N.Loc) (w : PlE H)
    (rc : ∀ n, Irr (w.adicCompletion H.E) n → WD (E := H.E) (A := N.plOm.1 w) (w := w) (N.plOm.2 w))
    (hrc : RecLaws rc) (hs : ∀ n a, WD.lpDim a = n → ∃ π, rc n π = a)
    (hW : ∀ σ, what₂.isot (N.j i) σ ≠ ⊥ → A.lpDim (A.locW i σ w) = R.r)
    (hV : ∀ P, A.lpDim (A.locV i P w) = R.r + R.t)
    (hmu : ∃ (χ : _) (h : IsSmoothChar χ), IsUnitaryChar χ ∧
      rc 1 (Irr.ofDet 1 χ h) = T.e w (A.locG (A.muC i) w))
    (heta : ∃ (χ : _) (h : IsSmoothChar χ), rc 1 (Irr.ofDet 1 χ h) = T.e w (A.locG A.etaTinv w)) :
    ∃ S : ReadAt T i w, S.rc = rc := by sorry
