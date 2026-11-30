-- Prove2me | Theorems.hex_59.hex_05.Thm_Formalism_L2_Pj_coreJExists_at
-- name    : Formalism.L2.Pj.coreJExists_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:44:48.570177+00:00
-- url     : https://prove2.me/theorems/59055370-33b9-59fc-bffa-52781540a64f
-- title:
--   Pj: core JExists at
-- statement:
--   The Pj construction uses the core JExists at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CoreAt.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CoreAt.lean#L51-L59

import Definitions.hex_c4.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonal
import Definitions.hex_84.hex_a8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreAt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
variable (D : D7) (hF : OFull D) (hz : OZeta D) (hN : N1ab) (l : Level (hostOfRecord D))
  (hl : l.M = D.host.g 0 * D.host.g 1 ∧ l.A = 1)

theorem Formalism.L2.Pj.coreJExists_at (hN1c : N1c) (pb : Fin 2 → HeightOneSpectrum (𝓞 D.host.K))
    (hg : ∀ k, ((D.host.g k : ℕ) : 𝓞 D.host.K) ∈ (pb k).asIdeal)
    (hb : l.Mb = ∏ k, (pb k).asIdeal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)))
    (chiW : ℕ → ((parAt D hF hz hN l hl).c.F →+* ℂ) → (AE D)ˣ →* Circle)
    (L : LawsJRest hN1c (parAt D hF hz hN l hl) (parAt_pq D hF hz hN l hl) chiW) :
    ∃ T : CoreJ D, LawsJ T ∧ T.pb = pb ∧ T.Q = parAt D hF hz hN l hl ∧ HEq T.chiW chiW := by sorry
