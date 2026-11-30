-- Prove2me | Theorems.hex_88.hex_69.Thm_GRH_coprime_reciprocal_transfer_preserves_every_logarithmic_order
-- name    : GRH.coprime_reciprocal_transfer_preserves_every_logarithmic_order
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T07:52:48.240014+00:00
-- url     : https://prove2.me/theorems/88695481-92a1-48e4-9d5a-6ea1a267e5f1
-- title:
--   Coprime reciprocal Möbius sums preserve each uniform logarithmic order
-- statement:
--   For every integer k≥0, a uniform O(N/R(N)^k) estimate on reduced Möbius progression sums implies an O(sqrt(q)/R(U)^k) estimate on the coprime reciprocal sum, with one constant across all q and U. Here R(U)=sqrt(1+log(U+1)).
-- source:
--   Supporting the centered Möbius bilinear bound requested at https://prove2.me/theorems/5000f709-1ce6-4ce6-a1ad-637c5b963006 . Uses the El Marraki inequality as formalized in https://prove2.me/theorems/28f844e6-7b1e-4f25-bbd7-6539566e251f and the finite prime removal argument in https://prove2.me/submissions/b73a3363-e64e-4682-b876-64d7495c96e8 .

import Definitions.hex_9e.hex_07.Def_GRH_MoebiusLogMoments

open Finset Filter Topology GRH.LogarithmicMoebius GRH.AdditiveMoebiusSpectrum GRH.LogMoments

theorem GRH.coprime_reciprocal_transfer_preserves_every_logarithmic_order (k : ℕ) (h : reduced k) : harmonic k := by sorry
