-- Prove2me | Theorems.hex_61.hex_66.Thm_P2M_Formalism_BasicNotions_Examples__splH_6033793ce07f
-- name    : P2M_Formalism_BasicNotions_Examples__splH_6033793ce07f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T07:01:45.843183+00:00
-- url     : https://prove2.me/theorems/61667566-2733-5d05-9220-b5191c304654
-- title:
--   P2 M Formalism Basic Notions Examples  spl H 6033793ce07f: P2 M Formalism Basic Notions Examples  spl H 6033793ce07f
-- statement:
--   The P2 M Formalism Basic Notions Examples  spl H 6033793ce07f construction uses the P2 M Formalism Basic Notions Examples  spl H 6033793ce07f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/LocAtB.lean#L459-L499
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/LocAtB.lean#L459-L499

import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e0.hex_ad.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtA
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain HeightOneSpectrum WithZero ValuativeRel Formalism.MainNotions.S.Loc
open scoped TensorProduct
variable {R : Ranks} (H : Host R)

theorem P2M_Formalism_BasicNotions_Examples__splH_6033793ce07f (hg : ∀ k, (placesOver H.E (H.g k)).ncard = Module.finrank ℚ H.E)
    (hj : ∀ k, H.g k ≠ 2 ∧ jacobiSym (-(H.d : ℤ)) (H.g k) = 1) (v : HeightOneSpectrum (𝓞 H.F))
    (hv : resChar v ∈ ({H.g 0, H.g 1} : Finset ℕ)) :
    Nonempty (SplitAt (slocH H v).Fp (slocH H v).Ep (slocH H v).cj (resChar v)) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«splH» := P2M_Formalism_BasicNotions_Examples__splH_6033793ce07f
