-- Prove2me | Theorems.hex_95.hex_c0.Thm_GlobalTheory_ProjColim_projective_eventually_of_finitePresentation
-- name    : GlobalTheory.ProjColim.projective_eventually_of_finitePresentation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:11:01.455132+00:00
-- url     : https://prove2.me/theorems/95c06b61-20d5-5693-9193-8dad8b35aa74
-- title:
--   Proj Colim: projective eventually of finite Presentation
-- statement:
--   The Proj Colim construction uses the projective eventually of finite Presentation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveEventuallyFilteredColimitAlgebra.lean#L40-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveEventuallyFilteredColimitAlgebra.lean#L40-L66

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_27.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyFiniteBaseChangeFilteredColimitStatement
import Definitions.hex_fd.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialSystemEventuallySolvableColimitStatement
import Definitions.hex_7f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBaseChangeOfPresentationMatrixSplitStatement
import Definitions.hex_6a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPresentationMatrixOfProjectiveBaseChangeStatement
import Definitions.hex_0a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveEventuallyFilteredColimitAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ProjColim

theorem GlobalTheory.ProjColim.projective_eventually_of_finitePresentation : ∀ (J : Type) [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommRingCat.{0}) (c : Cocone F), IsColimit c → ∀ (j : J) (M : Type) [AddCommGroup M]
    [Module (F.obj j) M] [Module.FinitePresentation (F.obj j) M],
    (letI : Algebra (F.obj j) c.pt := (c.ι.app j).hom.toAlgebra;
      Module.Projective c.pt (c.pt ⊗[F.obj j] M)) →
    ∃ (k₀ : J) (f₀ : j ⟶ k₀), ∀ (k : J) (f : k₀ ⟶ k),
      letI : Algebra (F.obj j) (F.obj k) := (F.map (f₀ ≫ f)).hom.toAlgebra;
      Module.Projective (F.obj k) (F.obj k ⊗[F.obj j] M) := by sorry
