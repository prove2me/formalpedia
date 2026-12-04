-- Prove2me | Theorems.hex_5f.hex_b1.Thm_UpperTheory_V_FieldIso_finMap_locGL
-- name    : UpperTheory.V.FieldIso.finMap_locGL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:10:12.502078+00:00
-- url     : https://prove2.me/theorems/5fb16189-a4d8-5428-ad72-bcc16c5ddf3d
-- title:
--   Field Iso: fin Map loc GL
-- statement:
--   The Field Iso construction uses the fin Map loc GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/InfinitesimalCharacterPullback/HasInfCharPullSub.lean#L509-L525
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/InfinitesimalCharacterPullback/HasInfCharPullSub.lean#L509-L525

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_61.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_InfinitesimalCharacterPullback_HasInfCharPullSub
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 Formalism.L2.Host Formalism.L2.Host.CT GlobalTheory.CuspRep
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.FieldIso
variable {E F : Type} [Field E] [NumberField E] [IsTotallyComplex E] [Field F] [NumberField F] [IsTotallyComplex F] {a : ℕ}
variable (j : E ≃+* F)
omit [IsTotallyComplex E] [IsTotallyComplex F]

theorem UpperTheory.V.FieldIso.finMap_locGL (v : HeightOneSpectrum (𝓞 F)) (g : GL (Fin a) (v.adicCompletion F)) :
    GeneralLinearGroup.map (finMap j)
      (locGL E a (plMap j.symm v) (Units.mapEquiv (compEquiv j.symm v).mapMatrix.toMulEquiv g)) = locGL F a v g := by sorry
