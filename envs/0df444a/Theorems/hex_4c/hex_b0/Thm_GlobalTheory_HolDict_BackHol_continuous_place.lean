-- Prove2me | Theorems.hex_4c.hex_b0.Thm_GlobalTheory_HolDict_BackHol_continuous_place
-- name    : GlobalTheory.HolDict.BackHol.continuous_place
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:36:35.700025+00:00
-- url     : https://prove2.me/theorems/4cb0c327-b930-5ea8-b678-e2e5201519f8
-- title:
--   Back Hol: continuous place
-- statement:
--   The Back Hol construction uses the continuous place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicAdelicFormOfBoundedSection.lean#L14-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicAdelicFormOfBoundedSection.lean#L14-L33

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegativeFrameDomainProductOpenPreconnectedStable
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_6c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormalStatement
import Definitions.hex_5c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDomainFramesEqGramFramesUnitaryStatement
import Definitions.hex_6d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicAdelicFormOfBoundedSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.BackHol

theorem GlobalTheory.HolDict.BackHol.continuous_place {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    {τ : L →+* ℂ} {θ : Ainf F ⊗[F] L →+* ℂ} (hθ : Formalism.MainNotions.StandardLattice.IsInfEmb τ θ) :
    Continuous fun z : AF F ⊗[F] L => θ (Algebra.TensorProduct.map (fstA F) (AlgHom.id F L) z) := by sorry
