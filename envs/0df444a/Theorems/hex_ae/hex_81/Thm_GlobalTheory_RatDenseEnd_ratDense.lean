-- Prove2me | Theorems.hex_ae.hex_81.Thm_GlobalTheory_RatDenseEnd_ratDense
-- name    : GlobalTheory.RatDenseEnd.ratDense
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:07:28.447669+00:00
-- url     : https://prove2.me/theorems/ae817da6-0345-54dd-a3fe-ce161c168bdc
-- title:
--   Rat Dense End: rat Dense
-- statement:
--   The Rat Dense End construction uses the rat Dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommutesAllOfCommutesRationalUnitaryPoints.lean#L112-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommutesAllOfCommutesRationalUnitaryPoints.lean#L112-L236

import Mathlib
import Definitions.hex_22.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeTie
import Definitions.hex_cf.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MvPolynomialClearDenominatorsEval
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_68.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexLevelSelfDualStabilizerEqProdLocal
import Definitions.hex_72.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfVanishSkewHermitianStatement
import Definitions.hex_9a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CayleyTransformSkewMemUnitaryGroupStatement
import Definitions.hex_6d.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutesAllOfCommutesRationalUnitaryPoints
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RatDenseEnd

theorem GlobalTheory.RatDenseEnd.ratDense (D : D7) (V : Formalism.BasicNotions.TH.HSp D)
    (Q : MvPolynomial (D.what₂.Tau × Fin V.rank × Fin V.rank) ℂ)
    (hQ : ∀ γE : GL (Fin V.rank) D.host.E, γE ∈ Formalism.UG.UJ (D.sp.cm.sig : D.host.E →+* D.host.E) V.gram →
      MvPolynomial.eval (fun p => Formalism.BasicNotions.TH.tauE D p.1
        ((γE : Matrix (Fin V.rank) (Fin V.rank) D.host.E) p.2.1 p.2.2)) Q = 0) :
    Q = 0 := by sorry
