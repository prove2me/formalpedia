-- Prove2me | Theorems.hex_65.hex_fa.Thm_P2M_PositivityTheory_RgUd_TP_Desc_Restr_Ppull2B_isClosedEmbedding___33a9f3541b10
-- name    : P2M_PositivityTheory_RgUd_TP_Desc_Restr_Ppull2B_isClosedEmbedding___33a9f3541b10
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:18:19.308425+00:00
-- url     : https://prove2.me/theorems/65fa44b9-8c92-5165-bf7e-0905a6206c62
-- title:
--   P2 M Positivity Theory Rg Ud TP Desc Restr Ppull2 B is Closed Embedding   33a9f3541b10: P2 M Positivity Theory Rg Ud TP Desc Restr Ppull2 B is Closed Embedding   33a9f3541b10
-- statement:
--   The P2 M Positivity Theory Rg Ud TP Desc Restr Ppull2 B is Closed Embedding   33a9f3541b10 construction uses the P2 M Positivity Theory Rg Ud TP Desc Restr Ppull2 B is Closed Embedding   33a9f3541b10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/RestrictedCharpolys/FibVanPull.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/RestrictedCharpolys/FibVanPull.lean#L23-L24

import Definitions.hex_0e.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_PullPieces
import Definitions.hex_8f.hex_c9.Def_GroundTheory_AutomorphicForms_WhittakerLSpace
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_8e.hex_85.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_FibVanPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Whittaker Set Topology
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.Ppull2B
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n N q : ℕ} {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)} {Z' : Subalgebra k (Matrix (Fin N) (Fin N) k)}
  {φ : Matrix (Fin n) (Fin n) k →+* Matrix (Fin N) (Fin N) k} {e : (Fin n → k) ≃+ (Fin N → k)}

theorem P2M_PositivityTheory_RgUd_TP_Desc_Restr_Ppull2B_isClosedEmbedding___33a9f3541b10 (hd : PhiData q Z Z' φ e) : IsClosedEmbedding (Φ φ e) := by sorry

alias «PositivityTheory».«RgUd».«TP».«Desc».«Restr».«Ppull2B».«isClosedEmbedding_Φ» := P2M_PositivityTheory_RgUd_TP_Desc_Restr_Ppull2B_isClosedEmbedding___33a9f3541b10
