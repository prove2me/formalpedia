-- Prove2me | Theorems.hex_98.hex_5e.Thm_UpperTheory_Gal_KunnethLefschetz_adicTop_of
-- name    : UpperTheory.Gal.KunnethLefschetz.adicTop_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:38:23.780434+00:00
-- url     : https://prove2.me/theorems/985e4b0e-833d-541a-9454-d507d3f8c161
-- title:
--   Kunneth Lefschetz: adic Top of
-- statement:
--   The Kunneth Lefschetz construction uses the adic Top of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/ProjectiveBaseChange/AdicTopOf.lean#L91-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/ProjectiveBaseChange/AdicTopOf.lean#L91-L127

import Definitions.hex_ff.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_BasisOne
import Definitions.hex_a2.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtProps
import Definitions.hex_da.hex_a3.Def_Development_EtaleCohomology_EtaleTrace_FrobTraceOf
import Definitions.hex_e9.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_ProjectiveBaseChange_AdicTopOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace CrystallineSemistableComparison ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct DirectSum
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz

theorem UpperTheory.Gal.KunnethLefschetz.adicTop_of (hR : RingL) (h1 : ProjBC) (h2 : SumCl) (h3 : SumBC) (h4 : GeomPb) (h5 : SumHl) (h6 : PiBC) (h7 : DualSum)
    (h8 : Perm) (h9 : IntFun) (h10 : CupEx) : AdicTop := by sorry
