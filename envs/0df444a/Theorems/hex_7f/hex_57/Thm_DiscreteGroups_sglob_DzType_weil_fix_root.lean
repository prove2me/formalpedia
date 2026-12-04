-- Prove2me | Theorems.hex_7f.hex_57.Thm_DiscreteGroups_sglob_DzType_weil_fix_root
-- name    : DiscreteGroups.sglob.DzType.weil_fix_root
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:43:26.600966+00:00
-- url     : https://prove2.me/theorems/7f57e962-bde0-516c-8213-61c4148dae48
-- title:
--   Dz Type: weil fix root
-- statement:
--   The Dz Type construction uses the weil fix root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzTameRec.lean#L32-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzTameRec.lean#L32-L75

import Mathlib
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_10.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIneOfUnit
import Definitions.hex_f7.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalArtinLocalIdeleInjectiveStatement
import Definitions.hex_51.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinInertiaIsUnitAt
import Definitions.hex_9a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfRootCongrOfDerivUnit
import Definitions.hex_30.hex_5d.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTameRec
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocLanglands Neutral.B1
  GlobalTheory.HeckeGal
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {M Ω : Type} [Field M] [NumberField M] [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω]
  {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 M)}
omit [IsAlgClosure M Ω]

theorem DiscreteGroups.sglob.DzType.weil_fix_root (h : IsPlaceOver A v) (s : Weil h) (ζ : Ω) (hζ : ζ ^ (normV v - 1) = 1) :
    (s : G M Ω) ζ = ζ := by sorry
