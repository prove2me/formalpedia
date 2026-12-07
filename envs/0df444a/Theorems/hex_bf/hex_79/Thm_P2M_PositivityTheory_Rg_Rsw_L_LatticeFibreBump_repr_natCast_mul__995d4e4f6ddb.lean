-- Prove2me | Theorems.hex_bf.hex_79.Thm_P2M_PositivityTheory_Rg_Rsw_L_LatticeFibreBump_repr_natCast_mul__995d4e4f6ddb
-- name    : P2M_PositivityTheory_Rg_Rsw_L_LatticeFibreBump_repr_natCast_mul__995d4e4f6ddb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:34:18.178796+00:00
-- url     : https://prove2.me/theorems/bf798dce-8a42-50de-a4f5-eb71d8635e50
-- title:
--   P2 M Positivity Theory Rg Rsw L Lattice Fibre Bump repr nat Cast mul  995d4e4f6ddb: P2 M Positivity Theory Rg Rsw L Lattice Fibre Bump repr nat Cast mul  995d4e4f6ddb
-- statement:
--   The P2 M Positivity Theory Rg Rsw L Lattice Fibre Bump repr nat Cast mul  995d4e4f6ddb construction uses the P2 M Positivity Theory Rg Rsw L Lattice Fibre Bump repr nat Cast mul  995d4e4f6ddb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ThetaIdempotents/ThetaCoefficients/FinCptOfIntegrable.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ThetaIdempotents/ThetaCoefficients/FinCptOfIntegrable.lean#L33-L37

import Definitions.hex_51.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_SiegelWeilHermitianFormula
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_2f.hex_e7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleCompactSetsStatement
import Definitions.hex_67.hex_19.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_FinCptOfIntegrable
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ENNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LatticeFibreBump
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField F] [NumberField E]

theorem P2M_PositivityTheory_Rg_Rsw_L_LatticeFibreBump_repr_natCast_mul__995d4e4f6ddb {d : ℕ} (b : Module.Basis (Fin d) F E) {R : Type} [CommRing R]
    [Algebra F R] (N : ℕ) (y : R ⊗[F] E) (k : Fin d) :
    (Algebra.TensorProduct.basis R b).repr ((N : R ⊗[F] E) * y) k =
      (N : R) * (Algebra.TensorProduct.basis R b).repr y k := by sorry

alias «PositivityTheory».«Rg».«Rsw».«L».«LatticeFibreBump».«repr_natCast_mul'» := P2M_PositivityTheory_Rg_Rsw_L_LatticeFibreBump_repr_natCast_mul__995d4e4f6ddb
