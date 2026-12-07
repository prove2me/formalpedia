-- Prove2me | Theorems.hex_86.hex_9d.Thm_GlobalTheory_TwClassForms_herm_norm_basis
-- name    : GlobalTheory.TwClassForms.herm_norm_basis
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:18:03.613801+00:00
-- url     : https://prove2.me/theorems/869dbe17-6bb3-51e3-8928-aacfacbaf4aa
-- title:
--   Tw Class Forms: herm norm basis
-- statement:
--   The Tw Class Forms construction uses the herm norm basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjugacyClassesEquivUnitsModNormsNonspli.lean#L67-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjugacyClassesEquivUnitsModNormsNonspli.lean#L67-L77

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAevalEqOfSeparable
import Definitions.hex_7f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SesqAsym
import Definitions.hex_6a.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AntidiagTwistedNorm
import Definitions.hex_82.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramMatrixTraceFormBasisChangeStatement
import Definitions.hex_84.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormDetUnitAndTwistStatement
import Definitions.hex_f6.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormOfEqualGramTraceFormsStatement
import Definitions.hex_d1.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraceFormOfTwistedNormCharpolyStatement
import Definitions.hex_6a.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjugacyClassesEquivUnitsModNormsNonspli
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.TwClassForms

theorem GlobalTheory.TwClassForms.herm_norm_basis (K : GlobalTheory.UnitLemma.UQ) (B : GlobalTheory.UnitLemma.InvAlg K) (a : ℕ) (β t : B.Aˣ)
    (b : Module.Basis (Fin a) K.E B.A) : ∃ b' : Module.Basis (Fin a) K.E B.A,
      ∀ i j, B.herm ((β : B.A) * (t * B.σ t)) (b i) (b j) = B.herm β (b' i) (b' j) := by sorry
