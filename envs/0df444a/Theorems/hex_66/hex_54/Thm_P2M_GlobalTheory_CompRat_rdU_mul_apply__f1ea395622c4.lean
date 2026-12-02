-- Prove2me | Theorems.hex_66.hex_54.Thm_P2M_GlobalTheory_CompRat_rdU_mul_apply__f1ea395622c4
-- name    : P2M_GlobalTheory_CompRat_rdU_mul_apply__f1ea395622c4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T12:33:06.613866+00:00
-- url     : https://prove2.me/theorems/66549aee-18f0-5730-a9eb-621a965e01a9
-- title:
--   P2 M Global Theory Comp Rat rd U mul apply  f1ea395622c4: P2 M Global Theory Comp Rat rd U mul apply  f1ea395622c4
-- statement:
--   The P2 M Global Theory Comp Rat rd U mul apply  f1ea395622c4 construction uses the P2 M Global Theory Comp Rat rd U mul apply  f1ea395622c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/CompConstMulMemHolSub.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/CompConstMulMemHolSub.lean#L28-L36

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_37.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFormsFiniteDimensionalOf
import Definitions.hex_21.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GGConn
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_be.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompConstMulMemHolSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.CompRat
open GlobalTheory GlobalTheory.CompRat

theorem P2M_GlobalTheory_CompRat_rdU_mul_apply__f1ea395622c4 {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ} (U : Unf Xo c σ r)
    (f f' : Rul Xo c) (k : U.Comp) (x : Frame (U.X k).Ψ r) :
    rdU U (f * f') k x = rdU U f k x * rdU U f' k x := by sorry

alias «GlobalTheory».«CompRat».«rdU_mul_apply'» := P2M_GlobalTheory_CompRat_rdU_mul_apply__f1ea395622c4
