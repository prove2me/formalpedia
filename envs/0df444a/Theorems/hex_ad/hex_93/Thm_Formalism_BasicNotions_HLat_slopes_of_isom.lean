-- Prove2me | Theorems.hex_ad.hex_93.Thm_Formalism_BasicNotions_HLat_slopes_of_isom
-- name    : Formalism.BasicNotions.HLat.slopes_of_isom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:23:50.480732+00:00
-- url     : https://prove2.me/theorems/ad93be03-bb6e-513a-8034-7520998250a1
-- title:
--   HLat: slopes of isom
-- statement:
--   The HLat construction uses the slopes of isom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L16-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L16-L35

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions

theorem Formalism.BasicNotions.HLat.slopes_of_isom {K : Type} [Field K] [NumberField K] [StarRing K] (A B : HLat K)
    (ψ : A.V →ₗ[K] B.V) (hA : ∀ v, IsUnit (A.X v).det) (hB : ∀ v, IsUnit (B.X v).det)
    (hψ : Function.Injective ψ)
    (hn : ∀ v x, Formalism.HermitianLatticesTheory.normAt A.b A.X v x = Formalism.HermitianLatticesTheory.normAt B.b B.X v (ψ x))
    (hfg : A.L.FG) (hL : A.L.map (ψ.restrictScalars (𝓞 K)) = B.L) :
    A.mu = B.mu ∧ A.muMax = B.muMax ∧ A.muMin = B.muMin ∧ A.lcv = B.lcv ∧ A.rank = B.rank := by sorry
