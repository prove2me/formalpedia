-- Prove2me | Theorems.hex_cd.hex_55.Thm_GlobalTheory_SatInd_indepDatum_hval
-- name    : GlobalTheory.SatInd.indepDatum_hval
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:31:27.00479+00:00
-- url     : https://prove2.me/theorems/cd558582-efb9-5705-bad2-09a8f3fc867e
-- title:
--   Sat Ind: indep Datum hval
-- statement:
--   The Sat Ind construction uses the indep Datum hval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InertHeckeOperatorIndepOfInertDatum.lean#L105-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InertHeckeOperatorIndepOfInertDatum.lean#L105-L137

import Definitions.hex_5f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GEquivIntL
import Definitions.hex_61.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertHeckeOperatorIndepOfInertDatum
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_21.hex_4f.Thm_GlobalTheory_SatInd_gEquiv_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial Formalism.UG GlobalTheory.SatInd
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SatInd
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
  {v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))} {w : HeightOneSpectrum (𝓞 L)}

theorem GlobalTheory.SatInd.indepDatum_hval (Dv Dv' : InertDatum L n v w) (h' : Formalism.UG.GU Dv'.σw n → ℂ)
    (hbi : IsBiInv (Formalism.UG.KU Dv'.σw n) h') (x : GAf L n) :
    Dv'.hval h' (Dv'.loc x) =
      Dv.hval (fun y => h' (guMap (gEquiv Dv Dv') (gEquiv_comm Dv Dv') n y)) (Dv.loc x) := by sorry
