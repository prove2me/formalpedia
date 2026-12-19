-- Prove2me | Theorems.hex_6e.hex_f6.Thm_UpperTheory_Gal_projectedFormsSystemPart_glueN
-- name    : UpperTheory.Gal.projectedFormsSystemPart.glueN
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T02:16:57.721614+00:00
-- url     : https://prove2.me/theorems/6ef67a7f-94c8-56f9-848a-2878f8e4e6e3
-- title:
--   projected Forms System Part: glue N
-- statement:
--   The projected Forms System Part construction uses the glue N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PlainTorsionPairs/IrrArithPointsAutomorphicAway.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PlainTorsionPairs/IrrArithPointsAutomorphicAway.lean#L47-L49

import Definitions.hex_97.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_WeakOfAtt
import Definitions.hex_40.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_NormAbsPowUnif
import Definitions.hex_9d.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_WinUnl
import Definitions.hex_78.hex_45.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_ClassicalityIrreducibleArith
import Definitions.hex_95.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PlainTorsionPairs_IrrArithPointsAutomorphicAway
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.W UpperTheory.V.Af UpperTheory.GalN.V UpperTheory.V.Z.Win UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
open UpperTheory.V.HV (Coef)
open UpperTheory UpperTheory.Gal UpperTheory.Gal.projectedFormsSystemPart
variable {F Ω : Type} [Field F] [NumberField F] [IsCMField F] [Field Ω] [Algebra F Ω] {l : ℕ} [Fact l.Prime] {n : ℕ}
variable {u u' : Plc (Lp F)} {ι : Qbar l ≃+* ℂ} {r : G F Ω →* GL (Fin n) (Qbar l)}

theorem UpperTheory.Gal.projectedFormsSystemPart.glueN (hn : 1 ≤ n) (hu : u ≠ u') (h : AutOffN u ι r) (h' : AutOffN u' ι r) :
    AutCsd0 ι r ∧ (Continuous r → WitA ι r) := by sorry
