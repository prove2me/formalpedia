-- Prove2me | Theorems.hex_b6.hex_69.Thm_GlobalTheory_IsoCompl_hO_proj
-- name    : GlobalTheory.IsoCompl.hO_proj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:47:05.002997+00:00
-- url     : https://prove2.me/theorems/b66921ac-2228-57be-967f-100f16d1ae49
-- title:
--   Iso Compl: h O proj
-- statement:
--   The Iso Compl construction uses the h O proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalComplementIsotropicSandwich.lean#L392-L406
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalComplementIsotropicSandwich.lean#L392-L406

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_c9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalComplementIsotropicSandwich
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IsoCompl
open GlobalTheory.MixModel
variable {D : D7} (V W : HSp D) {a b : ℕ} (P : Matrix (Fin W.rank) (Fin a) D.host.E)
  (Q : Matrix (Fin b) (Fin V.rank) D.host.E) (P' : Matrix (Fin a) (Fin W.rank) D.host.E)
  (Q' : Matrix (Fin V.rank) (Fin b) D.host.E)

theorem GlobalTheory.IsoCompl.hO_proj (x γ : WO V W) :
    hO V W (GlobalTheory.IsoMean.emb V W P Q (P'.map (incA D) ⬝ x ⬝ Q'.map (incA D) : Mx D a b)) γ =
      hO V W x ((W.gram⁻¹ * P'ᴴ * (Pᴴ * W.gram)).map (incA D) ⬝ γ ⬝ (V.gram⁻¹ * Qᴴ * (Q'ᴴ * V.gram)).map (incA D) : WO V W) := by sorry
