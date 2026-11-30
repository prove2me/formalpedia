-- Prove2me | Theorems.hex_5a.hex_99.Thm_PositivityTheory_EqVol_conj_congGrp
-- name    : PositivityTheory.EqVol.conj_congGrp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:08:55.881217+00:00
-- url     : https://prove2.me/theorems/5a993549-a05c-5a90-8b3b-1a617a3c60b1
-- title:
--   Eq Vol: conj cong Grp
-- statement:
--   The Eq Vol construction uses the conj cong Grp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/DiagMulVecTmul.lean#L103-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/DiagMulVecTmul.lean#L103-L122

import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_87.hex_76.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultilinearSubMem
import Definitions.hex_5e.hex_a1.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_InclAdInjective
import Definitions.hex_b7.hex_7d.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_CongCompactOpen
import Definitions.hex_e8.hex_28.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisBis
import Definitions.hex_20.hex_d0.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_DiagMulVecTmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cmp
open scoped TensorProduct

theorem PositivityTheory.EqVol.conj_congGrp {R : Type} [CommRing R] {N : ℕ} {A A' B B' : AddSubgroup (Fin N → R)} (g : GL (Fin N) R)
    (h1 : ∀ x, x ∈ A ↔ (g : Matrix (Fin N) (Fin N) R) *ᵥ x ∈ B)
    (h2 : ∀ x, x ∈ A' ↔ (g : Matrix (Fin N) (Fin N) R) *ᵥ x ∈ B') (k : GL (Fin N) R) :
    g⁻¹ * k * g ∈ congGrp A A' ↔ k ∈ congGrp B B' := by sorry
