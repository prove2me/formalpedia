-- Prove2me | Theorems.hex_64.hex_35.Thm_Formalism_L2_SG_Pf_Act_split_mapLF
-- name    : Formalism.L2.SG.Pf.Act.split_mapLF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:14:44.533742+00:00
-- url     : https://prove2.me/theorems/6435acb9-1fcc-5f0e-add6-c8c328dde2b0
-- title:
--   Act: split map LF
-- statement:
--   The Act construction uses the split map LF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RatIota.lean#L394-L414
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RatIota.lean#L394-L414

import Mathlib
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_71.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ActFrame
import Definitions.hex_a2.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IotaDictPf
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Act
open Formalism.L2.SG.Pf Formalism.L2.SG.Saturated
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.TermOp Formalism.L2.SG.Full
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D}

theorem Formalism.L2.SG.Pf.Act.split_mapLF (Y : Full X) {u' : D.what₂.Word} {Λ' : Submodule (𝓞 D.host.E) (VS D).V} (hΛ' : Λ' ∈ Y.what₂ u')
    {γ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) :
    ∃ (f : Fin D.R.rS → (VS D).V) (L : Submodule (𝓞 D.host.E) (VS D).V),
      (∀ a b, (VS D).hT (f a) (f b) = 0) ∧
      (∀ a b, (VS D).hT ((mapLF γ (lf D (X.Fu u'))).fl.e a) (f b) = if a = b then 1 else 0) ∧
      (∀ x ∈ L, ∀ a, (VS D).hT ((mapLF γ (lf D (X.Fu u'))).fl.e a) x = 0 ∧ (VS D).hT (f a) x = 0) ∧
      Formalism.HermitianLatticesTheory.gmap γ Λ' = latSpan (aaS D) (mapLF γ (lf D (X.Fu u'))).fl.e ⊔ L ⊔
        latSpan (fun a => (aaS D a)⁻¹) f := by sorry
