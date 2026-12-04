-- Prove2me | Theorems.hex_62.hex_60.Thm_Formalism_L2_SG_Pf_scalarFrameCT_explicit
-- name    : Formalism.L2.SG.Pf.scalarFrameCT_explicit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:35:21.798924+00:00
-- url     : https://prove2.me/theorems/6260ce7b-823f-5887-8496-6e5f67ae4d15
-- title:
--   Pf: scalar Frame CT explicit
-- statement:
--   The Pf construction uses the scalar Frame CT explicit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfM.lean#L187-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfM.lean#L187-L204

import Mathlib
import Definitions.hex_0b.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePf
import Definitions.hex_83.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfM
import Theorems.hex_a6.hex_c6.Thm_Formalism_L2_SG_Pf_ScalarFramePf_gfacts_of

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
  Formalism.L2.SG.Pf.ScalarFramePf

theorem Formalism.L2.SG.Pf.scalarFrameCT_explicit (hI : IotaStep) (D : D7) (Z : LocDat D) (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    {T T' : D.host.E} (F : LFlag (VS D) D.R.rS T) (F' F'' : LFlag (VS D) D.R.rS T')
    (β : (VS D).V ≃ₗ[D.host.E] (VS D).V) (Tn T'n : ℕ)
    (hF : FixedHyp D Λ F) (hl' : IsLift Λ F') (hl'' : IsLift Λ F'') (hc' : IsFixedConv Λ (gS D) F')
    (hc'' : IsFixedConv Λ (gS D) F'') (ha' : IsAdmissible Λ (gS D) F F') (ha'' : IsAdmissible Λ (gS D) F F'')
    (hP : IsPair Λ F F' F'' β (gS D)) (hg' : IsGeneric Λ (gS D) F F') (hg'' : IsGeneric Λ (gS D) F F'')
    (hs : Lat.s0 Λ F F' F'' β D.R.k = 1) (hsc : IsScalar Λ F F' F'' β) (hG' : Gval F F' ≠ 0)
    (hG'' : Gval F F'' ≠ 0) (hT : T ≠ 0) (hT' : T' ≠ 0) (p : PlF D) :
    (locH Z p).Ident (locTerm Z p Λ F F' Tn T'n) (locTerm Z p Λ F F'' Tn T'n) (LinearEquiv.refl _ _)
        (phiP Z p Λ (frame F) (frameAct (frame F') (admXi D Λ F F')⁻¹) (frameAct (frame F'') (admXi D Λ F F'')⁻¹) β
          (gfacts_of Λ F F' F'' β hF hl' hl'' hc' hc'' hP hs hsc hG' hG'' hT hT')) ∧
      (locH Z p).Respects (locTerm Z p Λ F F' Tn T'n) (locTerm Z p Λ F F'' Tn T'n) (LinearEquiv.refl _ _)
        (phiP Z p Λ (frame F) (frameAct (frame F') (admXi D Λ F F')⁻¹) (frameAct (frame F'') (admXi D Λ F F'')⁻¹) β
          (gfacts_of Λ F F' F'' β hF hl' hl'' hc' hc'' hP hs hsc hG' hG'' hT hT')) := by sorry
