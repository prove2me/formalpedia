-- Prove2me | Theorems.hex_4e.hex_44.Thm_GlobalTheory_CoverNorm_generatesAt_genAt_pow
-- name    : GlobalTheory.CoverNorm.generatesAt_genAt_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:16:01.014482+00:00
-- url     : https://prove2.me/theorems/4e44419a-2c06-551b-8ba5-f1dff4c85be0
-- title:
--   Cover Norm: generates At gen At pow
-- statement:
--   The Cover Norm construction uses the generates At gen At pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverNormsPullbackPower.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverNormsPullbackPower.lean#L23-L25

import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_a0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsPullbackAlongCover
import Definitions.hex_ab.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverNormsPullbackPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverNorm
open GlobalTheory.Cartier GlobalTheory.CxPts ReciprocityTheory.ChartRestriction.G
variable {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F}

theorem GlobalTheory.CoverNorm.generatesAt_genAt_pow (D : Y.Dv) (k : ℕ) (x : Y.X) : (k • D).GeneratesAt x (genAt D x ^ k) := by sorry
