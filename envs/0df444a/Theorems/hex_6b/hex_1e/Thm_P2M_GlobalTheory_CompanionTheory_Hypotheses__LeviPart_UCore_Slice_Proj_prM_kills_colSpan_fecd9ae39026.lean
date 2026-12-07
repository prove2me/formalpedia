-- Prove2me | Theorems.hex_6b.hex_1e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_Proj_prM_kills_colSpan_fecd9ae39026
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_Proj_prM_kills_colSpan_fecd9ae39026
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:27:42.655268+00:00
-- url     : https://prove2.me/theorems/6b1efd6a-dad9-59fe-bd0b-855aeb82cc59
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice Proj pr M kills col Span fecd9ae39026: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice Proj pr M kills col S
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice Proj pr M kills col Span fecd9ae39026 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice Proj pr M kills col Span fecd9ae39026 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HermitianFormChangeOfBasisLie.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HermitianFormChangeOfBasisLie.lean#L18-L33

import Mathlib
import Definitions.hex_bb.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CTFrameMatMulGram
import Definitions.hex_80.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HermitianFormChangeOfBasisLie
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Slice GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Slice.Proj
open GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Slice
open scoped GlobalTheory.MixModel
variable {D : D7} {V V' : HSp D} {ι : V'.V →ₗ[D.host.E] V.V} {m : ℕ}
  {X : Matrix (Fin V.rank) (Fin m) D.host.E} {T : Finset (Fin m)}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_Proj_prM_kills_colSpan_fecd9ae39026
    (h : ∀ i ∈ upTo T, ∀ v' : V'.V, V.hT (V.frame.equivFun.symm fun j => X j i) (ι v') = 0)
    {z : Fin V.rank → AF D.host.F ⊗[D.host.F] D.host.E} (hz : z ∈ colSpan D.host.F X (upTo T)) :
    (adMat D.host.F (prM V V' ι)) *ᵥ z = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«Slice».«Proj».«prM_kills_colSpan» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_Proj_prM_kills_colSpan_fecd9ae39026
