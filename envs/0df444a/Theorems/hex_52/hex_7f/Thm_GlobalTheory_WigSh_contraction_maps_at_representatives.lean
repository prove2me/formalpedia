-- Prove2me | Theorems.hex_52.hex_7f.Thm_GlobalTheory_WigSh_contraction_maps_at_representatives
-- name    : GlobalTheory.WigSh.contraction_maps_at_representatives
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:47:15.763126+00:00
-- url     : https://prove2.me/theorems/527fc851-6c5c-55ab-a066-c277d5e54b32
-- title:
--   Wig Sh: contraction maps at representatives
-- statement:
--   The Wig Sh construction uses the contraction maps at representatives property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ContractionMapsAtRepresentatives.lean#L161-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ContractionMapsAtRepresentatives.lean#L161-L347

import Mathlib
import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_07.hex_8a.Def_Formalism_HermitianCurvature_BigCellVanishingOfCommute
import Definitions.hex_54.hex_af.Def_Formalism_HermitianCurvature_StatementU
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Jets_WigMap
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_09.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormSubRight
import Definitions.hex_46.hex_05.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsPolyDegStar
import Definitions.hex_17.hex_88.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ContractionMapsAtRepresentatives
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
open GlobalTheory GlobalTheory.WigSh
open Matrix

theorem GlobalTheory.WigSh.contraction_maps_at_representatives :
    ∃ c₃ : ℝ, ∀ (Wp : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ
        Wp] (Wq : Type) [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ
        Wq] (Wqp : Type) [NormedAddCommGroup Wqp] [InnerProductSpace ℂ Wqp] [FiniteDimensional ℂ
        Wqp] (Wqm : Type) [NormedAddCommGroup Wqm] [InnerProductSpace ℂ Wqm] [FiniteDimensional ℂ
        Wqm] (k r : ℕ) (D : _root_.Formalism.FourierDecayAlt.B.RealPlaceData k r Wp Wq) (Dp
        : _root_.Formalism.FourierDecayAlt.B.RealPlaceData k r Wp Wqp) (Dm
        : _root_.Formalism.FourierDecayAlt.B.RealPlaceData k r Wp Wqm) (ν' : (Fin (2 * r + k + 1) →
        ℂ)) (m₀ : _root_.Formalism.FourierDecayAlt.Q.Mx k r) (n₀ : ℕ) (b : ℝ) (Ap' : (Fin (2 * r + k
        + 1) → ℂ) → (Wqp →L[ℂ] Wq)) (Am' : (Fin (2 * r + k + 1) → ℂ) → (Wqm →L[ℂ]
        Wq)), Dp.z = D.z → Dp.z' = D.z' → (∀ h ∈ _root_.Formalism.QuantumDeterminants.UWset k r D.z, Dp.π h = D.π h) → Dp.μSS = D.μSS → Dm.z = D.z → Dm.z' = D.z' → (∀ h ∈ _root_.Formalism.QuantumDeterminants.UWset k r D.z, Dm.π h = D.π h) → Dm.μSS = D.μSS → _root_.Formalism.FourierDecayAlt.D.IsBaseFrame D ν' m₀ → _root_.GlobalTheory.WigSh.WigMap k r D.z' Dp.π' D.π' n₀ Ap' → _root_.GlobalTheory.WigSh.WigMap k r D.z' Dm.π' D.π' n₀ Am' → (∀ ω, _root_.Formalism.QuantumDeterminants.inWb k r ω → _root_.Formalism.QuantumDeterminants.herm (_root_.Formalism.QuantumDeterminants.Hpk
        k r) ω D.z' = 0 → ∀ v : Wq, (_root_.Formalism.QuantumDeterminants.herm
        (_root_.Formalism.QuantumDeterminants.Hpk k r) ω ω).re ^ n₀ * ‖v‖ ^ 2 ≤ (3 * b) ^ (2 *
        n₀) * (‖ContinuousLinearMap.adjoint (Ap' ω) v‖ ^ 2 + ‖ContinuousLinearMap.adjoint (Am' ω) v‖
        ^ 2)) → ∃ (Ap : _root_.Formalism.FourierDecayAlt.Q.Mx k r → (Wqp →L[ℂ] Wq)) (Am
        : _root_.Formalism.FourierDecayAlt.Q.Mx k r → (Wqm →L[ℂ] Wq)) (ApPt
        : _root_.Formalism.FourierDecayAlt.C.LPt → (Wqp →L[ℂ] Wq)) (AmPt
        : _root_.Formalism.FourierDecayAlt.C.LPt → (Wqm →L[ℂ] Wq)), (∃ (t : ℕ) (c
        : Fin t → _root_.Formalism.FourierDecayAlt.Q.Mx k r → ℂ) (L : Fin t → (Wqp →L[ℂ]
        Wq)), (∀ i, _root_.Formalism.FourierDecayAlt.U.IsPolyDeg (n₀ * (r + 1)) (c
        i)) ∧ ∀ g, Ap g = ∑ i, c i g • L i) ∧ (∃ (t : ℕ) (c
        : Fin t → _root_.Formalism.FourierDecayAlt.Q.Mx k r → ℂ) (L : Fin t → (Wqm →L[ℂ]
        Wq)), (∀ i, _root_.Formalism.FourierDecayAlt.U.IsPolyDeg (n₀ * (r + 1)) (c
        i)) ∧ ∀ g, Am g = ∑ i, c i g • L i) ∧ (∀ γ, _root_.Formalism.FourierDecayAlt.D.IsLocPt γ (r
        + 1) → 0 < _root_.Formalism.FourierDecayAlt.D.ptG (_root_.Formalism.QuantumDeterminants.Tz k
        r D.z * _root_.Formalism.QuantumDeterminants.Tz k r
        D.z') r γ → ∀ g ∈ _root_.Formalism.FourierDecayAlt.B.GV k r, _root_.Formalism.QuantumDeterminants.Zhat k r D.z D.z' g = _root_.Formalism.FourierDecayAlt.D.ptMatN γ (r
        +
        1) → _root_.Formalism.FourierDecayAlt.D.IsDFrame D ν' m₀ g → ApPt γ = Ap g ∧ AmPt γ = Am g) ∧ (∀ g, Ap g = Ap' (_root_.GlobalTheory.WigSh.omg
        k r D.z D.z' g) ∧ Am g = Am' (_root_.GlobalTheory.WigSh.omg k r D.z D.z' g)) ∧ (∀ (A₀
        : ℝ) (f : _root_.Formalism.FourierDecayAlt.Q.Mx k r → (Wq →L[ℂ] Wp)), c₃ * ((r : ℝ) +
        1) ^ 2 * ((r : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) +
        1) ≤ A₀ → _root_.Formalism.FourierDecayAlt.B.InCC A₀ 1 f → (∀ γ, _root_.Formalism.FourierDecayAlt.D.IsLocPt γ (r
        + 1) → 0 < _root_.Formalism.FourierDecayAlt.D.ptG (_root_.Formalism.QuantumDeterminants.Tz k
        r D.z * _root_.Formalism.QuantumDeterminants.Tz k r
        D.z') r γ → _root_.Formalism.FourierDecayAlt.D.vecV Dp ν' m₀ (fun g => (f g).comp (Ap
        g)) γ = (_root_.Formalism.FourierDecayAlt.D.vecV D ν' m₀ f γ).comp (ApPt
        γ)) ∧ (∀ γ, _root_.Formalism.FourierDecayAlt.D.IsLocPt γ (r +
        1) → 0 < _root_.Formalism.FourierDecayAlt.D.ptG (_root_.Formalism.QuantumDeterminants.Tz k r
        D.z * _root_.Formalism.QuantumDeterminants.Tz k r
        D.z') r γ → _root_.Formalism.FourierDecayAlt.D.vecV Dm ν' m₀ (fun g => (f g).comp (Am
        g)) γ = (_root_.Formalism.FourierDecayAlt.D.vecV D ν' m₀ f γ).comp (AmPt
        γ))) ∧ (∀ γ, _root_.Formalism.FourierDecayAlt.D.IsLocPt γ (r +
        1) → 0 < _root_.Formalism.FourierDecayAlt.D.ptG (_root_.Formalism.QuantumDeterminants.Tz k r
        D.z * _root_.Formalism.QuantumDeterminants.Tz k r D.z') r γ → ∀ v : Wq, ‖v‖ ^ 2 ≤ (3 *
        b) ^ (2 * n₀) * (_root_.Formalism.QuantumDeterminants.Tz k r D.z' /
        _root_.Formalism.FourierDecayAlt.D.ptG (_root_.Formalism.QuantumDeterminants.Tz k r D.z *
        _root_.Formalism.QuantumDeterminants.Tz k r D.z') r γ) ^ n₀ * (‖ContinuousLinearMap.adjoint
        (ApPt γ) v‖ ^ 2 + ‖ContinuousLinearMap.adjoint (AmPt γ) v‖ ^
        2)) ∧ (∀ γ, _root_.Formalism.FourierDecayAlt.D.IsLocPt γ (r +
        1) → 0 < _root_.Formalism.FourierDecayAlt.D.ptG (_root_.Formalism.QuantumDeterminants.Tz k r
        D.z * _root_.Formalism.QuantumDeterminants.Tz k r
        D.z') r γ → ‖ApPt γ‖ ^ 2 ≤ (_root_.Formalism.FourierDecayAlt.D.ptG
        (_root_.Formalism.QuantumDeterminants.Tz k r D.z * _root_.Formalism.QuantumDeterminants.Tz k
        r D.z') r γ / _root_.Formalism.QuantumDeterminants.Tz k r
        D.z') ^ n₀) ∧ (∀ γ, _root_.Formalism.FourierDecayAlt.D.IsLocPt γ (r +
        1) → 0 < _root_.Formalism.FourierDecayAlt.D.ptG (_root_.Formalism.QuantumDeterminants.Tz k r
        D.z * _root_.Formalism.QuantumDeterminants.Tz k r
        D.z') r γ → ‖AmPt γ‖ ^ 2 ≤ (_root_.Formalism.FourierDecayAlt.D.ptG
        (_root_.Formalism.QuantumDeterminants.Tz k r D.z * _root_.Formalism.QuantumDeterminants.Tz k
        r D.z') r γ / _root_.Formalism.QuantumDeterminants.Tz k r D.z') ^ n₀) := by sorry
