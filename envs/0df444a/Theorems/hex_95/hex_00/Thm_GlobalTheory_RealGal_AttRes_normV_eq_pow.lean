-- Prove2me | Theorems.hex_95.hex_00.Thm_GlobalTheory_RealGal_AttRes_normV_eq_pow
-- name    : GlobalTheory.RealGal.AttRes.normV_eq_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:16:17.122487+00:00
-- url     : https://prove2.me/theorems/95009bd6-1349-5afd-8c79-a32e590a2bf6
-- title:
--   Att Res: norm V eq pow
-- statement:
--   The Att Res construction uses the norm V eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/RealGaloisRepresentations/IwahoriSphericalTransfer/FinrankAdjoinSqrtNegOne.lean#L93-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/RealGaloisRepresentations/IwahoriSphericalTransfer/FinrankAdjoinSqrtNegOne.lean#L93-L100

import Mathlib
import Definitions.hex_6f.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BcDefs
import Definitions.hex_bd.hex_0e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_RealGaloisRepresentations_IwahoriSphericalTransfer_FinrankAdjoinSqrtNegOne
import Theorems.hex_58.hex_d9.Thm_GlobalTheory_Pst_normV_eq_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published UpperTheory.V.Af.Bc
open GlobalTheory GlobalTheory.RealGal
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
variable {L : Type} [Field L] [NumberField L] [Algebra F L]

theorem GlobalTheory.RealGal.AttRes.normV_eq_pow (w : HeightOneSpectrum (𝓞 L)) :
    normV w = normV (w.under (𝓞 F)) ^ w.asIdeal.inertiaDeg (𝓞 F) := by sorry
