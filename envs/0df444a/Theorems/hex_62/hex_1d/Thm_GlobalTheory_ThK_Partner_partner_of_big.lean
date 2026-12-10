-- Prove2me | Theorems.hex_62.hex_1d.Thm_GlobalTheory_ThK_Partner_partner_of_big
-- name    : GlobalTheory.ThK.Partner.partner_of_big
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T05:17:12.944362+00:00
-- url     : https://prove2.me/theorems/621d3365-62c0-5f70-86ee-fe23e4d5fa3c
-- title:
--   Partner: partner of big
-- statement:
--   The Partner construction uses the partner of big property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalMatchingExists.lean#L47-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalMatchingExists.lean#L47-L89

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_00.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelCoinvariantStatement
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatchingExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Partner
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.BigNZ
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {R : RealMaps F a a'} {Rf : FinMaps F a a'}

theorem GlobalTheory.ThK.Partner.partner_of_big (hK : KP) (hM : IsMatched B G X om om' R Rf) {Φ} (hΦ : Φ ∈ PolData B G.M) :
    ∃ Φ' ∈ G.M'.So B.ψ B.τ₁, PolMatch B G X R Rf Φ Φ' := by sorry
