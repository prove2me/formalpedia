-- Prove2me | Theorems.hex_97.hex_0e.Thm_Formalism_L2_Pj_crude_inf
-- name    : Formalism.L2.Pj.crude_inf
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T08:40:50.194882+00:00
-- url     : https://prove2.me/theorems/970e3209-79e0-47a5-8680-2cd0542fa850
-- title:
--   Pj: crude inf
-- statement:
--   The Pj construction uses the crude inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ConjNeSelfOfCM.lean#L189-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ConjNeSelfOfCM.lean#L189-L210

import Definitions.hex_95.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeOrd
import Definitions.hex_ad.hex_73.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeDiv
import Definitions.hex_cf.hex_c1.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeMin
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_98.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ConjNeSelfOfCM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open MvPowerSeries NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} [StarRing (𝓞 E)]

theorem Formalism.L2.Pj.crude_inf {T : CDVR} {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB T.Fr d O) (h : PS T.Fr 2 d)
    (hg : B.IsCanonGauge T.Fr h) (w0 : O) (k : ℕ) (uvec : Lt1 Dw → Fin d → T.Fr) (hsat : SatDir T uvec)
    (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (ha : DomW Dw a) (hn : Fintype.card (Lt1 Dw) ≤ n)
    {K : Type} [Field K] [NumberField K] {la : HeightOneSpectrum (𝓞 K)} {io : K →+* T.Fr} {e : ℕ}
    (ho : OverLa la T.V io e) :
    crudeInf B h w0 k uvec e a n ≤ (crudeBd la (DF Dw a) : EReal) ∧
      (DF Dw a < resCharOf la → crudeInf B h w0 k uvec e a n ≤ 0) := by sorry
