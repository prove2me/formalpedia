-- Prove2me | Theorems.hex_54.hex_3d.Thm_Formalism_L2_Pj_tieReading_of
-- name    : Formalism.L2.Pj.tieReading_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:48:24.40572+00:00
-- url     : https://prove2.me/theorems/543df6df-36e2-4e45-83db-5ecfb58a8d98
-- title:
--   Pj: tie Reading of
-- statement:
--   The Pj construction uses the tie Reading of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/TieReadingOf.lean#L65-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/TieReadingOf.lean#L65-L92

import Definitions.hex_c2.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpR
import Definitions.hex_a9.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieReadingOf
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
  ReciprocityTheory.ChartRestriction.G.T0 ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates
variable {D : D7} {T : Top D}

theorem Formalism.L2.Pj.tieReading_of (h : LawsP T) (j : ℕ) (hG : GenFrEx (T.Q.Xo j) T.Q.c)
    (d : ReciprocityTheory.ChartRestriction.G.T0.Data T.Q.c.F (Comp (T.Q.Xo j) T.Q.c) (fun Z => Om Z) (WTZ D.host.E) (fun Z => AC Z))
    (κ : Comp (T.Q.Xo j) T.Q.c → (T.U j T.σ₀).Comp)
    (hall : FnAlgClosed (T.Q.Xo j) T.Q.c → KappaTie j hG κ → KappaOnto h j hG κ → DTie h j hG d →
      NrmTie h j hG d κ →
      ∃ (R : ∀ Z, RdData1 d Z ((T.U j T.σ₀).X (κ Z)))
        (Gen : ∀ Z, Set (Frame ((T.U j T.σ₀).X (κ Z)).Ψ D.R.r))
        (pt : ∀ Z, Frame ((T.U j T.σ₀).X (κ Z)).Ψ D.R.r → (Om Z →+* ℂ)),
        ∀ Z, TieRd1Props h hG d κ Z (R Z) ∧ TieRd2Props d Z (R Z) (Gen Z) (pt Z) ∧ TieRd3Props d Z (R Z) ∧
          TieRd4Props d Z (R Z) (Gen Z)) :
    TieReadingSt h j hG d κ := by sorry
