-- Prove2me | Theorems.hex_8a.hex_61.Thm_Formalism_MainNotions_G_CountingStatementReduction_subOps_int
-- name    : Formalism.MainNotions.G.CountingStatementReduction.subOps_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:33:54.778392+00:00
-- url     : https://prove2.me/theorems/8a614884-c247-5ebe-ac03-9259615bea59
-- title:
--   Counting Statement Reduction: sub Ops int
-- statement:
--   The Counting Statement Reduction construction uses the sub Ops int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1122-L1234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1122-L1234

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees MvPolynomial Finset
open Classical
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.subOps_int (D : Formalism.BasicNotions.D7) (p n' : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (S0 : UniformizedDVR p O) (hG : AdmissibleDVR p n' O) (N r n : ℕ) (hn : 0 < n) (Lt : Letters (Fin N)) (S : Set (Fin N))
    (φ : Fin n → Fin r) (hφ : Function.Injective φ)
    (hEx : ∀ lam : Fin n → ℤ, ∃ e, IsIsoProjSet (subOps (KK O) Lt S φ) {lam} e)
    (d : Fin N → ℕ) (T : Set (Fin n → ℤ)) (e : Module.End (KK O) (MvPolynomial (Fin N × Fin r) (KK O)))
    (he : IsIsoProjSet (subOps (KK O) Lt S φ) T e) :
    (∀ F ∈ Pol (KK O) r d, e F ∈ Pol (KK O) r d) ∧
    ∀ L : Submodule O (MvPolynomial (Fin N × Fin r) (KK O)),
      (∀ u ∈ UZgens (glOps (KK O) r Lt S), ∀ F ∈ L, u F ∈ L) → (latticeMultidegreePart L d).FG →
      MQ (K := KK O) (latticeMultidegreePart L d) = ⊤ →
      ∀ F ∈ Pol (KK O) r d, F ∈ L →
        ((p : KK O) ^ (N0 n * Nat.log p (2 * degIn d S + n - 1))) • e F ∈ L := by sorry
