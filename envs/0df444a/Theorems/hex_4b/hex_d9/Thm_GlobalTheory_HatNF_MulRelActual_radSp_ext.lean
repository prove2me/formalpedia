-- Prove2me | Theorems.hex_4b.hex_d9.Thm_GlobalTheory_HatNF_MulRelActual_radSp_ext
-- name    : GlobalTheory.HatNF.MulRelActual.radSp_ext
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:14:30.616545+00:00
-- url     : https://prove2.me/theorems/4bd9a88b-6617-552c-9a05-1cd574de0432
-- title:
--   Mul Rel Actual: rad Sp ext
-- statement:
--   The Mul Rel Actual construction uses the rad Sp ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RadialMultipliersSatisfyNormalFormRelations.lean#L63-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RadialMultipliersSatisfyNormalFormRelations.lean#L63-L70

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_c0.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalFormActualOperatorsAlgebraicHypothesesStatement
import Definitions.hex_ae.hex_db.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialPairConstantsPointwiseAdjointBoundedStatement
import Definitions.hex_11.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EulerDerivMultipliersCommuteCoordOpsStatement
import Definitions.hex_12.hex_39.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalFormEntriesCommutatorMultiplierStatement
import Definitions.hex_bf.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConnectionMulRelOfEntryRelationsStatement
import Definitions.hex_18.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialMultipliersSatisfyNormalFormRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.MulRelActual
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
variable {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq}

theorem GlobalTheory.HatNF.MulRelActual.radSp_ext {Φ Ψ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π'}
    (h : ∀ x ∈ Q.DomR P.k P.r Bs.z Bs.z',
      (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2 = (Ψ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2) : Φ = Ψ := by sorry
