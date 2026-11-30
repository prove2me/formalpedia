-- Prove2me | Theorems.hex_64.hex_91.Thm_Formalism_L2_Col_lidxW_eq_lidx
-- name    : Formalism.L2.Col.lidxW_eq_lidx
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:49:21.846257+00:00
-- url     : https://prove2.me/theorems/64914d8c-c025-471b-a406-40def3e5ad15
-- title:
--   Col: lidx W eq lidx
-- statement:
--   The Col construction uses the lidx W eq lidx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AlgebraMapMemMaximalIdealPowIff.lean#L495-L498
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AlgebraMapMemMaximalIdealPowIff.lean#L495-L498

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_eb.hex_69.Def_Formalism_SizeWindowBrackets_SlopesHypothesisFinitePlaces
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K]
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem Formalism.L2.Col.lidxW_eq_lidx (w : HeightOneSpectrum (𝓞 K)) (A B : Submodule (𝓞 K) V) :
    lidxW w A B = Formalism.HermitianLatticesTheory.lidx w.asIdeal A B := by sorry
