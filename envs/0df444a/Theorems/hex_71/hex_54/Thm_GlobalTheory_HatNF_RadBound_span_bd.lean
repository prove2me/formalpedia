-- Prove2me | Theorems.hex_71.hex_54.Thm_GlobalTheory_HatNF_RadBound_span_bd
-- name    : GlobalTheory.HatNF.RadBound.span_bd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:18:09.249881+00:00
-- url     : https://prove2.me/theorems/7154f332-e02e-5be2-9162-52d59609c24a
-- title:
--   Rad Bound: span bd
-- statement:
--   The Rad Bound construction uses the span bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WordOperatorRadialPointwiseBound.lean#L140-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WordOperatorRadialPointwiseBound.lean#L140-L174

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_c0.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalFormActualOperatorsAlgebraicHypothesesStatement
import Definitions.hex_25.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointwiseBoundedOfMemBoundedFactorsMonoidStatement
import Definitions.hex_2e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersMemNormalFormProductSpanStatement
import Definitions.hex_28.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ListProdHatLettersMemNormalFormProductSpanStatement
import Definitions.hex_81.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialMultipliersSatisfyNormalFormRelationsStatement
import Definitions.hex_55.hex_19.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointwiseBoundedRadialOpsClosureAndFunctionsStatement
import Definitions.hex_1d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordOperatorColumnMemNormalFormProductSpanStatement
import Definitions.hex_19.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersProdMulMultiplierLeibnizStatement
import Definitions.hex_75.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordOperatorRadialPointwiseBound
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.RadBound
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq}

theorem GlobalTheory.HatNF.RadBound.span_bd {X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π'} {μ : Measure (Mt P.k P.r)}
    {L : LevelData (RA P Bs) P.r} {st : Start (RA P Bs)} {l0 : ℕ} {d : Q.NFData P (RA P Bs)}
    (hD : P5.IsData P Bs.z Bs.z' Bs.π Bs.π' X μ L st l0) (hN : IsNF X d) (T : Set (RA P Bs)) (i j n : ℕ)
    (y : RA P Bs) (hy : y ∈ nfSpan d T i j n) :
    Bd (fun q : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π' × ((Fin P.r → ℂ) × Q.Mx P.k P.r) =>
        q.2 ∈ Q.DomR P.k P.r Bs.z Bs.z')
      (fun H : List (RA P Bs) => H.length = n ∧ ∀ h ∈ H, h ∈ T) (fun H q => nv (H.prod.1 q.1) q.2)
      (fun q => (dR P Bs q.2.1 q.2.2)⁻¹ ^ i * (gR P Bs q.2.1 q.2.2)⁻¹ ^ j) (fun q => nv (y.1 q.1) q.2) := by sorry
