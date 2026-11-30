-- Prove2me | Theorems.hex_5a.hex_02.Thm_GlobalTheory_Mem_Chr_DetGroupModel_relDet_sign
-- name    : GlobalTheory.Mem.Chr.DetGroupModel.relDet_sign
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:51:07.349069+00:00
-- url     : https://prove2.me/theorems/5a02566d-0b2c-5781-8c45-0c9793faa5eb
-- title:
--   Det Group Model: rel Det sign
-- statement:
--   The Det Group Model construction uses the rel Det sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/DeterminantCharacterUnitaryApply.lean#L257-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/DeterminantCharacterUnitaryApply.lean#L257-L271

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_92.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowEqOneOfUnitary
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DeterminantCharacterUnitaryApply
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
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.DetGroupModel
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)

theorem GlobalTheory.Mem.Chr.DetGroupModel.relDet_sign (u k : H.Eˣ) (hu : (u : H.E) * H.conj (k : H.E) = k) (hu1 : (u : H.E) * H.conj (u : H.E) = 1)
    (hfin : {w | ordF w u ≠ 0}.Finite) {w w' : HeightOneSpectrum (𝓞 H.E)} (h : ConjPl H.conj.toRingEquiv w w') :
    ∃ x : Ideles H.E, relDetT H 1 (Submodule.span _ {fun _ => ((1 : H.Eˣ) : H.E)}) (Submodule.span _ {fun _ => (u : H.E)}) =
      QuotientGroup.mk (QuotientGroup.mk x) ∧
      valAt w' x * w.valuation H.E (k : H.E) = valAt w x * w'.valuation H.E (k : H.E) := by sorry
