-- Prove2me | Theorems.hex_cd.hex_76.Thm_Formalism_L2_G_stdSub_placesConst
-- name    : Formalism.L2.G.stdSub_placesConst
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:34:13.097526+00:00
-- url     : https://prove2.me/theorems/cd7629fd-d6f4-54e0-835f-9ce07957eb3d
-- title:
--   G: std Sub places Const
-- statement:
--   The G construction uses the std Sub places Const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/StdSubPlacesConst.lean#L44-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/StdSubPlacesConst.lean#L44-L59

import Definitions.hex_fc.hex_2f.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_HostPlacesWeight
import Definitions.hex_fb.hex_3d.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_StdSubPlacesConst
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
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.G
variable {p n' : ℕ} {W Qq Os Ks O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing Os] [IsDomain Os] [IsDiscreteValuationRing Os] [Field Ks] [Algebra Os Ks]
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ιs : Qq →+* Ks} {σ : Qq ≃+* Qq} {js : W →+* Os} {ws : Os}

theorem Formalism.L2.G.stdSub_placesConst (h : UnramifiedQuadraticSetting p n' W Qq Os Ks ιs σ js ws) (X : ExtOf Os Ks O Kf) (nV m r : ℕ)
    (lam0 : Fin nV → Fin n' → Fin (m + 1) → ℤ) (dom : ∀ v, IsDominant (lam0 v))
    (v : Fin (placesConst (setting_ext h X) nV m r lam0 dom).nV) :
    ∃ (Os' Ks' : Type) (_ : CommRing Os') (_ : IsDomain Os') (_ : IsDiscreteValuationRing Os') (_ : Field Ks')
      (_ : Algebra Os' Ks') (ιs' : (placesConst (setting_ext h X) nV m r lam0 dom).Qq v →+* Ks')
      (js' : (placesConst (setting_ext h X) nV m r lam0 dom).W v →+* Os') (ws' : Os')
      (φ : Os' →+* O) (φK : Ks' →+* Kf),
      (∀ x : Os', φK (algebraMap Os' Ks' x) = algebraMap O Kf (φ x)) ∧ φ.Finite ∧
      UnramifiedQuadraticSetting p ((placesConst (setting_ext h X) nV m r lam0 dom).n' v)
        ((placesConst (setting_ext h X) nV m r lam0 dom).W v) ((placesConst (setting_ext h X) nV m r lam0 dom).Qq v)
        Os' Ks' ιs' ((placesConst (setting_ext h X) nV m r lam0 dom).σ v) js' ws' ∧
      φK.comp ιs' = (placesConst (setting_ext h X) nV m r lam0 dom).ι v ∧
      φ.comp js' = (placesConst (setting_ext h X) nV m r lam0 dom).j v ∧
      φ ws' = (placesConst (setting_ext h X) nV m r lam0 dom).w := by sorry
