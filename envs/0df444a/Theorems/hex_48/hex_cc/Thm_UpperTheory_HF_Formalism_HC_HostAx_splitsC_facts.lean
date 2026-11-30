-- Prove2me | Theorems.hex_48.hex_cc.Thm_UpperTheory_HF_Formalism_HC_HostAx_splitsC_facts
-- name    : UpperTheory.HF.Formalism.HC.HostAx.splitsC_facts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:14:51.907378+00:00
-- url     : https://prove2.me/theorems/48cc0089-398c-54c4-9763-4345982196da
-- title:
--   Host Ax: splits C facts
-- statement:
--   The Host Ax construction uses the splits C facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/MuSplitsCfacts.lean#L51-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/MuSplitsCfacts.lean#L51-L104

import Definitions.hex_4c.hex_97.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_MuDefs
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IsRationalUnitaryDeterminantMap
import Definitions.hex_b3.hex_68.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_MuNotdvdmuWofunramified
import Definitions.hex_af.hex_e8.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_MuIsRteqoneofsubmem
import Definitions.hex_8c.hex_e4.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_splitComplete
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_ac.hex_3d.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_MuSplitsCfacts
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.HF
open NumberField IsDedekindDomain Formalism.HC Formalism.L2.Host GlobalTheory.Mem.Chr GlobalTheory
open scoped Pointwise

theorem UpperTheory.HF.Formalism.HC.HostAx.splitsC_facts :
    ∀ {φ : Frame} (H : HostAx φ) (p : ℕ), p.Prime → (p ≡ 1 [MOD H.condN] → SplitsC H.E p) ∧
      (SplitsC H.E p → ¬ p ∣ H.w ∧ H.w ∣ p - 1 ∧ ∀ v : HeightOneSpectrum (𝓞 H.E), ((p : ℕ) : 𝓞 H.E) ∈ v.asIdeal →
        Ideal.absNorm v.asIdeal = p ∧ ((p : ℕ) : 𝓞 H.E) ∉ v.asIdeal ^ 2 ∧ ¬ ConjPl H.conj.toRingEquiv v v ∧
        (∃ x : 𝓞 H.E, x ∈ v.asIdeal ∧ ∀ y : 𝓞 H.E, (y : H.E) = H.conj (x : H.E) → y ∉ v.asIdeal) ∧
        ∀ Q : HeightOneSpectrum (𝓞 H.K), ((p : ℕ) : 𝓞 H.K) ∈ Q.asIdeal → ∀ v', ConjPl H.conj.toRingEquiv v v' →
          ((p : ℕ) : 𝓞 H.E) ∈ v'.asIdeal ∧ (v.under (𝓞 H.K) = Q ↔ v'.under (𝓞 H.K) ≠ Q)) := by sorry
